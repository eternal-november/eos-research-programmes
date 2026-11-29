#version 330
flat in int id;
out vec4 color;
void main(){
  if(id==0)color=vec4(1,0,0,1);
  else if(id==1)color=vec4(0,1,0,1);
  else if(id==2)color=vec4(0,0,1,1);
  else color=vec4(1,1,0,1);
}
