/**
 * Rebuild the compiler-review evidence workbook from ./evidence/*.json.
 * Dependencies: Node.js 22+, @oai/artifact-tool (tested with 2.8.229), Python 3 standard library.
 * No source data are fetched. No numerical results are inferred from prose.
 * Usage: node build_workbook.mjs [package-directory] [--output file.xlsx]
 *        [--preview-dir directory] [--draft]
 * In Codex, use CODEX_PRIMARY_RUNTIME_NODE and its bundled node_modules.
 * Python only adds native XLSX hyperlinks and document defaults after the
 * artifact-tool authoring/export step; no alternate workbook library is used.
 */
import fs from 'node:fs/promises';
import path from 'node:path';
import os from 'node:os';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {Workbook, SpreadsheetFile} from '@oai/artifact-tool';

const args=process.argv.slice(2);
const option=(name,fallback)=>{const i=args.indexOf(name);return i<0?fallback:args[i+1];};
const base=path.resolve(args[0] && !args[0].startsWith('--') ? args[0] : path.dirname(fileURLToPath(import.meta.url)));
const outputFile=path.resolve(option('--output',path.join(base,'llm_compiler_evidence.xlsx')));
const previewDir=path.resolve(option('--preview-dir',path.join(os.tmpdir(),'compiler-evidence-previews')));
const read=async name=>JSON.parse(await fs.readFile(path.join(base,'evidence',name+'.json'),'utf8'));
const [studies,seeds,kernels,screening,search,counts]=await Promise.all([
  read('studies'),read('seed-screen'),read('kernel-catalogue'),read('screening-decisions'),read('search-log'),read('counts')
]);
const workbook=Workbook.create();
const font='Helvetica Neue';
const ink='#233B50', rule='#C9D3DC', pale='#F2F2F2';
const links=[];
const specs=[];
const col=n=>{let s='';for(n++;n;n=Math.floor((n-1)/26))s=String.fromCharCode(65+(n-1)%26)+s;return s;};
const text=x=>x===null||x===undefined?'':Array.isArray(x)?x.map(text).join('\n'):typeof x==='object'?JSON.stringify(x):x;
const literal=x=>typeof x==='string' && x.startsWith('=')?"'"+x:x;
const firstUrl=x=>typeof x==='string'?(x.match(/https?:\/\/[^\s"<>]+/)||[])[0]:Array.isArray(x)?x.map(firstUrl).find(Boolean):x&&typeof x==='object'?Object.values(x).map(firstUrl).find(Boolean):null;
function title(sheet,title,last){
  sheet.showGridLines=false;
  sheet.getRange(`B2:${last}3`).format.font={name:font,size:10,color:ink};
  sheet.getRange('B2').values=[[title]];
  sheet.getRange('B2').format.font={name:font,size:14,bold:true,color:ink};
  sheet.getRange(`B2:${last}2`).format.borders={bottom:{style:'thin',color:rule}};
  sheet.getRange('B3').values=[[sheet.name]];
  sheet.getRange('A1:A3').format.columnWidth=2.83203125;
  sheet.getRange('B2').format.rowHeight=20;
  sheet.getRange('B3').format.rowHeight=14;
  sheet.getRange('B4').format.rowHeight=8;
}
function fitRows(sheet,rows,columns,start){
  rows.forEach((row,i)=>{
    const lines=Math.max(1,...row.map((v,j)=>String(v??'').split('\n').reduce((n,t)=>n+Math.max(1,Math.ceil(t.length/(columns[j].width/5.4))),0)));
    sheet.getRange(`B${start+i}:${col(columns.length)}${start+i}`).format.rowHeight=Math.min(409,lines===1?14:lines*14+4);
  });
}
function tableSheet(name,heading,data,columns){
  const missing=[...new Set(data.flatMap(x=>Object.keys(x)))].filter(k=>!columns.some(c=>c.key===k) && !(name==='SearchLog' && k==='source_urls'));
  if(missing.length)throw Error(`${name}: unmapped source fields ${missing.join(', ')}`);
  const sh=workbook.worksheets.add(name), last=col(columns.length), end=data.length+6;
  title(sh,heading,last);
  const cells=data.map(x=>columns.map(c=>literal(c.key==='authors' && Array.isArray(x[c.key])?x[c.key].map(text).join('; '):text(x[c.key]))));
  sh.getRange(`B6:${last}${end}`).values=[columns.map(c=>c.label),...cells];
  sh.getRange(`B6:${last}${end}`).format={font:{name:font,size:10,color:ink},verticalAlignment:'center',wrapText:true};
  columns.forEach((c,i)=>{
    sh.getRange(`${col(i+1)}6:${col(i+1)}${end}`).format.columnWidthPx=c.width;
    if(c.key==='year')sh.getRange(`${col(i+1)}7:${col(i+1)}${end}`).format.numberFormat='0';
  });
  const table=sh.tables.add(`B6:${last}${end}`,true,name+'Table');
  table.style='TableStyleLight1';table.showBandedRows=false;table.showFilterButton=true;
  sh.getRange(`B6:${last}6`).format={fill:pale,font:{name:font,bold:true,color:ink,size:10},horizontalAlignment:'center'};
  fitRows(sh,[columns.map(c=>c.label),...cells],columns,6);
  sh.freezePanes.freezeRows(6);sh.freezePanes.freezeColumns(name==='SearchLog'?2:3);
  for(let i=0;i<data.length;i++)for(let j=0;j<columns.length;j++){
    if(columns[j].link){const url=firstUrl(data[i][columns[j].key]);if(url){
      const cell=`${col(j+1)}${i+7}`;links.push({sheet:name,cell,url});
      sh.getRange(cell).format.font={name:font,size:10,color:'#336B87',underline:'single'};
    }}
  }
  sh.getRange(`A1:A${end}`).format.columnWidth=2.83203125;
  specs.push({name,last,end,columns});return sh;
}
function columns(keys,labels={},widths={},linkKeys=[]){return keys.map(key=>({key,label:labels[key]||key.replaceAll('_',' '),width:widths[key]||320,link:linkKeys.includes(key)}));}
const summary=workbook.worksheets.add('Summary');
const studyKeys=['id','title','year','scope','source_depth','status','family','publication','authors','model_role','generated_artifact','consumer','correctness_oracle','evaluation','main_result','limitations','evidence_locator','discovery_route','key','extraction_stream','source_access_date','url','doi','arxiv','first_submission','source_snapshot_date','model_class','read_version','publication_url','metadata_note','published_title'];
const studyColumns=columns(studyKeys,{id:'Study ID',title:'Study title',scope:'Review scope',status:'Publication status',source_depth:'Reading depth',main_result:'Reported result',limitations:'Limits and qualifications'},
  {id:72,title:380,year:65,scope:100,source_depth:115,status:130,family:260,publication:290,authors:280,model_role:380,generated_artifact:310,consumer:280,correctness_oracle:410,evaluation:400,main_result:410,limitations:430,evidence_locator:330,discovery_route:330,key:210,extraction_stream:130,source_access_date:120,url:400,doi:280,arxiv:160,first_submission:130,source_snapshot_date:130,model_class:280,read_version:170,publication_url:400,metadata_note:400,published_title:380},['url','publication_url']);
const studySheet=tableSheet('Studies','LLMs integrated into compilers: extracted studies',studies,studyColumns);
const seedKeys=['seed_id','title','seed','authors','screening_decision','screening_rationale','matched_id','matched_record','match_basis','final_disposition','screening_depth','bibliography_text','urls','cited_locations','seed_label','seed_source','seed_locator','decision','reason','source_depth','primary_urls'];
tableSheet('SeedScreen','Survey bibliography screening',seeds,columns(seedKeys,{seed_id:'Seed ID',matched_id:'Study ID'},{seed_id:150,title:380,seed:300,authors:240,screening_decision:220,screening_rationale:430,matched_id:90,matched_record:220,match_basis:230,final_disposition:380,screening_depth:350,bibliography_text:600,urls:450,cited_locations:480,seed_label:220,seed_source:380,seed_locator:260,decision:220,reason:400,source_depth:170,primary_urls:450},['urls','seed_source','primary_urls']));
const kernelKeys=['catalogue_id','title','name','catalogue_type','catalogue_date','source_kind','review_state','matched_id','matched_record','match_basis','scope_decision','primary_url','canonical_source','urls','duplicate_of','hardware','kernel_languages','benchmarks','claimed_venue','claimed_status','snapshot_commit','snapshot_date','matched_translation_record','metadata_triage','metadata_triage_basis','followup_priority'];
tableSheet('KernelCatalogue','Kernel research catalogue: leads and linked studies',kernels,columns(kernelKeys,{catalogue_id:'Catalogue ID',matched_id:'Study ID',review_state:'Review state'},
  {catalogue_id:200,title:400,name:220,catalogue_type:140,catalogue_date:120,source_kind:240,review_state:240,matched_id:90,matched_record:210,match_basis:220,scope_decision:480,primary_url:420,canonical_source:230,urls:500,duplicate_of:180,hardware:180,kernel_languages:180,benchmarks:210,claimed_venue:170,claimed_status:170,snapshot_commit:350,snapshot_date:120,matched_translation_record:230,metadata_triage:220,metadata_triage_basis:450,followup_priority:180},['primary_url','urls']));
const screenRows=screening.map((x,i)=>({screen_id:`S${String(i+1).padStart(3,'0')}`,...x}));
const screenKeys=['screen_id','title','decision','reason','matched_id','scope','corpus_scope','source_depth','screen_stream','key','record_key','candidate','url','doi','date','seed_id','seed_label','seed_source','seed_locator','matched_record','primary_urls'];
tableSheet('Screening','Additional candidate screening decisions',screenRows,columns(screenKeys,{screen_id:'Screen ID',matched_id:'Study ID'},
  {screen_id:90,title:390,decision:330,reason:450,matched_id:90,scope:120,corpus_scope:140,source_depth:140,screen_stream:150,key:210,record_key:210,candidate:260,url:420,doi:280,date:120,seed_id:180,seed_label:220,seed_source:400,seed_locator:280,matched_record:220,primary_urls:460},['url','seed_source','primary_urls']));
const searchKeys=['log_id','query','engine','date','purpose','log_stream','source_urls_scope','note','record_key','source_depth','provenance_note','batch_id','snapshot_commit'];
const searchSheet=tableSheet('SearchLog','Search queries and returned source URLs',search,columns(searchKeys,{log_id:'Query ID'},
  {log_id:90,query:600,engine:160,date:120,purpose:410,log_stream:160,source_urls_scope:400,note:420,record_key:210,source_depth:150,provenance_note:460,batch_id:140,snapshot_commit:350}));
const sourceRows=[];for(const q of search)for(const u of q.source_urls||[])sourceRows.push([q.log_id,text(u)]);
const sourceStart=search.length+10, sourceEnd=sourceStart+sourceRows.length;
searchSheet.getRange(`B${sourceStart-1}`).values=[['Returned source URLs (batch association follows the query record)']];
searchSheet.getRange(`B${sourceStart-1}`).format.font={name:font,size:10,bold:true,color:ink};
searchSheet.getRange(`B${sourceStart}:C${sourceEnd}`).values=[['Query ID','Source URL'],...sourceRows];
searchSheet.getRange(`B${sourceStart}:C${sourceEnd}`).format={font:{name:font,size:10,color:ink},wrapText:true,verticalAlignment:'center'};
const sourceTable=searchSheet.tables.add(`B${sourceStart}:C${sourceEnd}`,true,'SearchSources');sourceTable.style='TableStyleLight1';sourceTable.showBandedRows=false;
searchSheet.getRange(`B${sourceStart}:C${sourceStart}`).format.fill=pale;
searchSheet.getRange(`B${sourceStart}:C${sourceStart}`).format.font.bold=true;
searchSheet.getRange(`B${sourceStart}:C${sourceStart}`).format.horizontalAlignment='center';
fitRows(searchSheet,[['Query ID','Source URL'],...sourceRows],[{width:90},{width:600}],sourceStart);
for(let i=0;i<sourceRows.length;i++){const u=firstUrl(sourceRows[i][1]);if(u){const cell=`C${sourceStart+i+1}`;links.push({sheet:'SearchLog',cell,url:u});searchSheet.getRange(cell).format.font={name:font,size:10,color:'#336B87',underline:'single'};}}

// The summary is formula-driven; source counts independently verify the extraction.
title(summary,'LLM compiler research: evidence coverage','H');
summary.getRange('B5:H28').format={font:{name:font,size:10,color:ink},verticalAlignment:'center'};
for(const [c,w] of Object.entries({B:320,C:95,D:100,E:28,F:350,G:105,H:130}))summary.getRange(`${c}5:${c}28`).format.columnWidthPx=w;
summary.getRange('B5').values=[['Search cut-off']];summary.getRange('C5').values=[[new Date(counts.access_date+'T00:00:00Z')]];summary.getRange('C5').setNumberFormat('yyyy-mm-dd');
summary.getRange('B6:D6').values=[['Review scope','Studies','Share']];
summary.getRange('F6:H6').values=[['Reading depth','Studies','Share']];
const n=studies.length+6;
for(let i=0;i<4;i++){
  const r=7+i,s=['Direct','Enabling','Adjacent','Context'][i];summary.getRange(`B${r}`).values=[[s]];
  summary.getRange(`C${r}`).formulas=[[`=COUNTIFS(Studies!$E$7:$E$${n},B${r})`]];summary.getRange(`D${r}`).formulas=[[`=IFERROR(C${r}/$C$11,"n.a.")`]];
}
summary.getRange('B11').values=[['Total extracted studies']];summary.getRange('C11').formulas=[['=SUM(C7:C10)']];summary.getRange('D11').formulas=[['=SUM(D7:D10)']];
for(let i=0;i<3;i++){
  const r=7+i;summary.getRange(`F${r}`).values=[[['full-text','abstract','metadata'][i]]];
  summary.getRange(`G${r}`).formulas=[[`=COUNTIFS(Studies!$F$7:$F$${n},F${r})`]];summary.getRange(`H${r}`).formulas=[[`=IFERROR(G${r}/$G$11,"n.a.")`]];
}
summary.getRange('F11').values=[['Total classified by depth']];summary.getRange('G11').formulas=[['=SUM(G7:G9)']];summary.getRange('H11').formulas=[['=SUM(H7:H9)']];
summary.getRange('B14:D14').values=[['Publication status','Studies','Share']];
for(let i=0;i<3;i++){
  const r=15+i;summary.getRange(`B${r}`).values=[[['peer-reviewed','preprint','unknown'][i]]];summary.getRange(`C${r}`).formulas=[[`=COUNTIFS(Studies!$G$7:$G$${n},B${r})`]];summary.getRange(`D${r}`).formulas=[[`=IFERROR(C${r}/$C$18,"n.a.")`]];
}
summary.getRange('B18').values=[['Total classified by publication']];summary.getRange('C18').formulas=[['=SUM(C15:C17)']];summary.getRange('D18').formulas=[['=SUM(D15:D17)']];
summary.getRange('F14:H14').values=[['Discovery and screening','Entries','Linked entries']];
summary.getRange('F15:F18').values=[['Search log'],['Survey bibliography entries'],['Kernel catalogue leads'],['Additional screening decisions']];
summary.getRange('G15:G18').formulas=[
  [`=COUNTA(SearchLog!B7:B${search.length+6})`],[`=COUNTA(SeedScreen!C7:C${seeds.length+6})`],
  [`=COUNTA(KernelCatalogue!B7:B${kernels.length+6})`],[`=COUNTA(Screening!B7:B${screenRows.length+6})`]
];
summary.getRange('H16').formulas=[[`=COUNTIFS(SeedScreen!H7:H${seeds.length+6},"?*")`]];
summary.getRange('H17').formulas=[[`=COUNTIFS(KernelCatalogue!I7:I${kernels.length+6},"?*")`]];
summary.getRange('B21').values=[['Scope and evidence']];summary.getRange('F21').values=[['Catalogue boundary']];
summary.getRange('B22').values=[['Direct denotes compiler-specific integration. Enabling, Adjacent and Context retain distinct roles. Publication status and reading depth are separate attributes.']];
summary.getRange('F22').values=[['Unreviewed catalogue leads are outside the study count. Seed and catalogue entries can link to the same study; their totals are not additive.']];
summary.getRange('B25').values=[['Refresh']];summary.getRange('F25').values=[['Evidence limits']];
summary.getRange('B26').values=[['Edit the canonical evidence JSON and rerun build_workbook.mjs. Summary formulas cover the current exported rows. Source URL lists are preserved below the query table in SearchLog.']];
summary.getRange('F26').values=[['No experiments were rerun. Reported results retain their baseline, oracle and limitations. Full-text denotes targeted reading, not independent replication.']];
for(const r of [6,14])for(const span of [`B${r}:D${r}`,`F${r}:H${r}`])summary.getRange(span).format={fill:pale,font:{name:font,size:10,bold:true,color:ink},horizontalAlignment:'center',rowHeight:14};
for(const r of [11,18])for(const span of [`B${r}:D${r}`,`F${r}:H${r}`])summary.getRange(span).format.borders={top:{style:'thin',color:rule}};
summary.getRange('B7:H18').format.rowHeight=14;
for(const a of ['B21','F21','B25','F25'])summary.getRange(a).format.font.bold=true;
for(const a of ['B22','F22','B26','F26'])summary.getRange(a).format.wrapText=true;
summary.getRange('B22:H22').format.rowHeight=56;summary.getRange('B26:H26').format.rowHeight=70;
for(const a of ['C7:D18','G7:H18'])summary.getRange(a).format.horizontalAlignment='right';
for(const a of ['D7:D11','D15:D18','H7:H11'])summary.getRange(a).setNumberFormat('0.0%');
summary.getRange('A1:A28').format.columnWidth=2.83203125;
for(const r of [6,14,21,25]){summary.getRange(`A${r}`).values=[['x']];summary.getRange(`A${r}`).format.font={name:font,size:10,color:'#CDD4DA'};}
specs.unshift({name:'Summary',last:'H',end:28});
workbook.recalculate();
const cells=['C7','C8','C9','C10','C11','G7','G8','G9','G11','G15','G16','G17','H17'];
const expected=[counts.scope.Direct,counts.scope.Enabling,counts.scope.Adjacent,counts.scope.Context,counts.records,counts.reading_depth['full-text'],counts.reading_depth.abstract,counts.reading_depth.metadata,counts.records,counts.search_log_entries,counts.seed_screen_entries,counts.kernel_catalogue_entries,counts.kernel_catalogue_linked];
for(let i=0;i<cells.length;i++){const actual=summary.getRange(cells[i]).values[0][0];if(actual!==expected[i])throw Error(`${cells[i]}: formula ${actual} != counts.json ${expected[i]}`);}
// An editable source classification must propagate to the count, then restore it.
const original=studySheet.getRange('E7').values[0][0];
const before=summary.getRange('C7').values[0][0];
studySheet.getRange('E7').values=[['Direct']];workbook.recalculate();
const changed=summary.getRange('C7').values[0][0];
if(changed!==before+(original==='Direct'?0:1))throw Error('Scope-count perturbation did not propagate');
studySheet.getRange('E7').values=[[original]];workbook.recalculate();
await fs.mkdir(previewDir,{recursive:true});
const inspection=await workbook.inspect({kind:'table',range:'Summary!B5:H18',include:'values,formulas',maxChars:6500,tableMaxRows:14,tableMaxCols:7});
await fs.writeFile(path.join(previewDir,'summary-inspection.ndjson'),inspection.ndjson);
const errors=await workbook.inspect({kind:'match',searchTerm:'#REF!|#DIV/0!|#VALUE!|#NAME\\?|#N/A|#NUM!|#NULL!|#SPILL!|#CALC!',options:{useRegex:true,maxResults:100},maxChars:1500});
await fs.writeFile(path.join(previewDir,'formula-errors.ndjson'),errors.ndjson);
for(const [sheetName,range,suffix] of [
 ['Summary','A1:H28','summary'],['Studies','A1:H10','studies'],['Studies','N6:R9','study-evidence'],
 ['SeedScreen','A1:G9','seed-screen'],['KernelCatalogue','A1:H9','kernel-catalogue'],['Screening','A1:G9','screening'],['SearchLog','A1:F9','search-log'],['SearchLog',`B${sourceStart}:C${sourceStart+5}`,'search-sources']
]){
 const preview=await workbook.render({sheetName,range,scale:1,format:'png'});
 await fs.writeFile(path.join(previewDir,suffix+'.png'),new Uint8Array(await preview.arrayBuffer()));
}
if(args.includes('--draft')){console.log(JSON.stringify({draft:true,records:studies.length,previewDir}));process.exit(0);}
await fs.mkdir(path.dirname(outputFile),{recursive:true});
const xlsx=await SpreadsheetFile.exportXlsx(workbook);await xlsx.save(outputFile);
// The export diagnostic is an intermediate, not part of the review package.
await fs.rm(outputFile+'.inspect.ndjson',{force:true});
const linkFile=path.join(previewDir,'native-links.json');await fs.writeFile(linkFile,JSON.stringify({links,specs}));
const py=String.raw`
import sys,json,zipfile,xml.etree.ElementTree as E
p,meta=sys.argv[1:]; m=json.load(open(meta)); S='http://schemas.openxmlformats.org/spreadsheetml/2006/main';R='http://schemas.openxmlformats.org/officeDocument/2006/relationships'; P='http://schemas.openxmlformats.org/package/2006/relationships'
E.register_namespace('',S);E.register_namespace('r',R)
with zipfile.ZipFile(p) as z: files={n:z.read(n) for n in z.namelist()}
w=E.fromstring(files['xl/workbook.xml']); names=[s.attrib['name'] for s in w.find('{'+S+'}sheets')]
calc=w.find('{'+S+'}calcPr')
if calc is None:calc=E.SubElement(w,'{'+S+'}calcPr')
calc.attrib.update(calcMode='autoNoTable',iterate='1',iterateCount='100',iterateDelta='0.001',fullCalcOnLoad='1')
views=w.find('{'+S+'}bookViews')
if views is not None:
 for v in views:v.set('activeTab','0')
defined=w.find('{'+S+'}definedNames')
if defined is None:
 defined=E.Element('{'+S+'}definedNames');w.insert(list(w).index(calc),defined)
for i,name in enumerate(names):
 if name!='Summary':E.SubElement(defined,'{'+S+'}definedName',{'name':'_xlnm.Print_Area','localSheetId':str(i)}).text="'"+name+"'!$A$1"
files['xl/workbook.xml']=E.tostring(w,encoding='utf-8',xml_declaration=True)
after={'printOptions','pageMargins','pageSetup','headerFooter','rowBreaks','colBreaks','customProperties','cellWatches','ignoredErrors','smartTags','drawing','legacyDrawing','legacyDrawingHF','picture','oleObjects','controls','webPublishItems','tableParts','extLst'}
for i,name in enumerate(names,1):
 part=f'xl/worksheets/sheet{i}.xml'; root=E.fromstring(files[part]); relpart=f'xl/worksheets/_rels/sheet{i}.xml.rels'
 rel=E.fromstring(files[relpart]) if relpart in files else E.Element('{'+P+'}Relationships')
 selected=[x for x in m['links'] if x['sheet']==name]
 if selected:
  hs=E.Element('{'+S+'}hyperlinks')
  ids={x.attrib.get('Id') for x in rel}; seq=1
  for x in selected:
   while f'rIdEvidence{seq}' in ids:seq+=1
   rid=f'rIdEvidence{seq}';seq+=1;ids.add(rid)
   E.SubElement(hs,'{'+S+'}hyperlink',{'ref':x['cell'],'{'+R+'}id':rid})
   E.SubElement(rel,'{'+P+'}Relationship',{'Id':rid,'Type':R+'/hyperlink','Target':x['url'],'TargetMode':'External'})
  pos=next((j for j,c in enumerate(root) if c.tag.split('}')[-1] in after),len(root));root.insert(pos,hs)
  files[relpart]=E.tostring(rel,encoding='utf-8',xml_declaration=True)
 def upsert(tag,attrs,before):
  e=root.find('{'+S+'}'+tag)
  if e is None:
   e=E.Element('{'+S+'}'+tag);pos=next((j for j,c in enumerate(root) if c.tag.split('}')[-1] in before),len(root));root.insert(pos,e)
  e.attrib.update(attrs);return e
 later={'headerFooter','rowBreaks','colBreaks','customProperties','cellWatches','ignoredErrors','smartTags','drawing','legacyDrawing','legacyDrawingHF','picture','oleObjects','controls','webPublishItems','tableParts','extLst'}
 upsert('pageMargins',{'left':'0.25','right':'0.25','top':'0.25','bottom':'0.25','header':'0','footer':'0'},later|{'pageSetup'})
 setup=upsert('pageSetup',{'orientation':'landscape'},later)
 if name=='Summary':
  props=root.find('{'+S+'}sheetPr')
  if props is None:props=E.Element('{'+S+'}sheetPr');root.insert(0,props)
  ps=props.find('{'+S+'}pageSetUpPr')
  if ps is None:ps=E.SubElement(props,'{'+S+'}pageSetUpPr')
  ps.set('fitToPage','1');setup.attrib.update(fitToWidth='1',fitToHeight='0');setup.attrib.pop('scale',None)
 files[part]=E.tostring(root,encoding='utf-8',xml_declaration=True)
styles=E.fromstring(files['xl/styles.xml'])
for f in styles.find('{'+S+'}fonts'):
 name=f.find('{'+S+'}name')
 if name is not None:name.set('val','Helvetica Neue')
for xf in list(styles.find('{'+S+'}cellXfs'))+list(styles.find('{'+S+'}cellStyleXfs')):
 a=xf.find('{'+S+'}alignment')
 if a is None:a=E.SubElement(xf,'{'+S+'}alignment')
 a.set('vertical','center');xf.set('applyAlignment','1')
files['xl/styles.xml']=E.tostring(styles,encoding='utf-8',xml_declaration=True)
if 'xl/theme/theme1.xml' in files:
 theme=E.fromstring(files['xl/theme/theme1.xml']);A='http://schemas.openxmlformats.org/drawingml/2006/main'
 for e in theme.findall('.//{'+A+'}fontScheme/{'+A+'}majorFont/{'+A+'}latin')+theme.findall('.//{'+A+'}fontScheme/{'+A+'}minorFont/{'+A+'}latin'):e.set('typeface','Helvetica Neue')
 files['xl/theme/theme1.xml']=E.tostring(theme,encoding='utf-8',xml_declaration=True)
with zipfile.ZipFile(p,'w',zipfile.ZIP_DEFLATED) as z:
 for name,b in files.items():z.writestr(name,b)
print(json.dumps({'native_hyperlinks':len(m['links']),'worksheets':names}))
`;
const result=spawnSync(process.env.CODEX_PRIMARY_RUNTIME_PYTHON||'python3',['-c',py,outputFile,linkFile],{encoding:'utf8'});
if(result.status!==0)throw Error(result.stderr);console.log(result.stdout.trim());
console.log(JSON.stringify({outputFile,records:studies.length,sourceUrls:sourceRows.length,previewDir}));
