from pathlib import Path
import sys
p=Path(sys.argv[1]).read_text()
def once(a,b):
    global p
    assert p.count(a)==1,a
    p=p.replace(a,b)
once(' for(int theta:{0,1}) for(int cue:{0,1}) for(int latent:{0,1,2,3}){',
''' for(int theta:{0,1}) for(int cue:{0,1}) for(int latent:{0,1,2,3})
 for(int channel:{1,2}) for(bool early:{false,true}){
   const bool markerAvailable=cue!=theta || latent==channel;
   const double markerAt=early?87.25:87.75;''')
once('if(message=="lost" || (now==85. && latent==0))signal.mean=',
'''if(message=="lost" || (now==85. && latent==0)
         || (now==markerAt && !markerAvailable))signal.mean=''')
once('   const Rat readAt(175,2);','''   bool markerArrived=false;
   w.b.endpoints["Base:10"].push_back({"Base"});
   w.app.callbacks["Base:10"]=[&](auto src,auto,auto,auto b){
      assert(src=="Maint" && b=="M");
      markerArrived=true;
   };
   auto dispatchMarker=[&](){
      now=markerAt;
      w.b.incomingMsgs.push_back({"Maint","Base","M",10});
      w.b.DispatchMessages();
      assert(w.b.incomingMsgs.empty());
   };
   if(early)dispatchMarker();
   const Rat readAt(175,2);''')
once('   bool finish;', '''   now=87.5;
   const bool seenAtBooking=markerArrived;
   if(!early)dispatchMarker();
   assert(markerArrived==markerAvailable);
   assert(seenAtBooking==(early && markerArrived));
   bool finish;''')
once('   std::cout<<"ROW "<<theta', '''   std::cout<<"MARKER "<<channel<<' '<<early<<' '<<seenAtBooking<<' '<<markerArrived<<" ROW "<<theta''')
print(p)
