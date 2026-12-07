import pickle, numpy as np
from math import comb
from scipy.optimize import linprog
V=pickle.load(open(__import__('sys').argv[1] if len(__import__('sys').argv)>1 else 'vecs.pkl','rb'))   # (p,u1,u2,u3,u0)
m=len(V)
# variables: f0..f4, w_1..w_m ; maximize margin z = 2|up m| - n  (Frankl fails iff z >= 1)
nv=5+m
def up_minus(): # coefficients of 2|up m_i| - n  (constant part separately)
    c=np.zeros(nv)
    # |up m| = f1*1 + f2*6 + f3*15 + f4*20 + 1 ; n = f0 + 7f1 + 21f2 + 35f3 + 35f4 + 1
    up=[0,1,6,15,20]; tot=[1,7,21,35,35]
    for t in range(5): c[t]=2*up[t]-tot[t]
    return c, 2*1-1
A=[];b=[];Aeq=[];beq=[]
# sum w p = 35 (f4 - 1)
r=np.zeros(nv); r[4]=-35
for j,v in enumerate(V): r[5+j]=v[0]
Aeq.append(r); beq.append(-35)
# sum w <= f0 - 1
r=np.zeros(nv); r[0]=-1
for j in range(m): r[5+j]=1
A.append(r); b.append(-1)
# sum w u_t <= 35*C(4,t)*(f_t - 1)
for t in (1,2,3):
    r=np.zeros(nv); r[t]=-35*comb(4,t)
    for j,v in enumerate(V): r[5+j]=v[t]
    A.append(r); b.append(-35*comb(4,t))
c,c0=up_minus()
# Frankl failure: c.x + c0 >= 1  ->  -c.x <= c0 - 1
A.append(-c); b.append(c0-1)
bounds=[(1,None)]*5+[(0,None)]*m
res=linprog(np.zeros(nv),A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=bounds,method='highs')
print("feasibility of Frankl failure:",res.status,res.message)
# also: maximise margin with n normalised, to see how far
res2=linprog(-c,A_ub=np.array(A[:-1]),b_ub=np.array(b[:-1]),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=bounds,method='highs')
print("max of 2|up m|-n:",res2.status, None if res2.status else -res2.fun+c0, None if res2.status else np.round(res2.x[:5],3))
