#version 330
uniform float cameraDistance;
uniform float htan;
uniform vec2 lateral;
uniform int maskBit;
flat out int id;
void main(){
  id=gl_VertexID;
  float x=id<2 ? -0.1 : 0.1;
  float y=(id%2)==0 ? -0.1 : 0.1;
  float cs=(1-htan*htan)/(1+htan*htan);
  float sn=2*htan/(1+htan*htan);
  float d=cameraDistance-x*sn;
  vec2 px=vec2(500*(lateral.x+x*cs)/d,500*(lateral.y+y)/d)+vec2(128.5);
  gl_Position=vec4(px/128-1,0,1);
  if (maskBit>0 && (maskBit & (1<<id))!=0) gl_Position=vec4(3,3,0,1);
}
