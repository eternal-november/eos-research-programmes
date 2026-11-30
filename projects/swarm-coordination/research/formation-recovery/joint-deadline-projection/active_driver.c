#include "verify.h"
/* This host driver invokes the author's compiled input-feasibility checker;
   no quaternion geometry or policies are being rebranded as rail geometry. */
extern char is_viable_exact(double *A,double *b,int N);
int main(void) {
  int n;
  while(scanf("%d",&n)==1){
    double A[3*MAX_CONSTRAINTS],b[MAX_CONSTRAINTS];
    if(n<0||n>MAX_CONSTRAINTS)return 1;
    for(int i=0;i<n;i++){
      if(scanf("%lf %lf %lf %lf",A+3*i,A+3*i+1,A+3*i+2,b+i)!=4)return 2;
      b[i]*=u_max;
    }
    printf("%d\n",is_viable_exact(A,b,n)!=0);
  }
}
