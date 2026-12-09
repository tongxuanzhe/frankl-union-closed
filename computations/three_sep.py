# 3-run W (step 1), adjacent pair y, y+1 inside a run: find classes d with O(y,d) cap O(y+1,d) empty (separating).
# Then greedy-cover all instances by candidate expressions built from y's position and the run/gap endpoints.
import sys, itertools
def instances(k):
    h=(k-1)//2
    for n in range(3, h+1):
        for l1 in range(2, n-1):            # y's run first, length >= 2 to hold an adjacent pair
            for l2 in range(1, n-l1):
                l3 = n-l1-l2
                if l3 < 1: continue
                m = k-n
                for g1 in range(1, m-1):
                    for g2 in range(1, m-g1):
                        g3 = m-g1-g2
                        if g3 < 1: continue
                        ends = [0, l1, l1+g1, l1+g1+l2, l1+g1+l2+g2, l1+g1+l2+g2+l3, k]
                        W = set(range(0,l1)) | set(range(ends[2], ends[3])) | set(range(ends[4], ends[5]))
                        T = set(range(k)) - W
                        for i in range(0, l1-1):
                            yield (l1,l2,l3,g1,g2,g3,i), ends, T, i
def O(k, T, y, d):
    S = T | {y}; L = [x for x in S if (x+d)%k in S]
    return {c for c in range(k) if all((x+c)%k in T for x in L)}
def seps(k, T, y):
    h=(k-1)//2; return {d for d in range(1,h+1) if not (O(k,T,y,d) & O(k,T,y+1,d))}
def cls(k, v): v %= k; return min(v, k-v)
def pool(k, ends, i, l1):
    h=(k-1)//2; P={}
    for ei,E in enumerate(ends):
        for s in (-1,0,1,2):
            P['E%d-i-%d'%(ei,s)] = cls(k, E-i-s)
    P['H']=h; P['H-1']=h-1
    for d in range(1,h+1):
        if abs(3*d-k)<=2: P['third%+d'%(3*d-k)]=d
    for t in (-2,-1,0,1,2):
        P.setdefault('third%+d'%t, 0)
    return P
k = int(sys.argv[1]); data=[]
for key, ends, T, i in instances(k):
    S = seps(k, T, i)
    if not S: print('COMPATIBLE ADJACENT PAIR', key); continue
    data.append((key, S, pool(k, ends, i, key[0])))
print('k', k, 'instances', len(data))
names = list(data[0][2].keys()); uncovered = list(range(len(data))); chosen=[]
while uncovered:
    best = max(names, key=lambda nm: sum(1 for t in uncovered if data[t][2][nm] in data[t][1] and data[t][2][nm] != 0))
    cnt = sum(1 for t in uncovered if data[t][2][best] in data[t][1] and data[t][2][best] != 0)
    if cnt == 0: print('cannot cover', len(uncovered)); print([data[t][0] for t in uncovered[:10]]); break
    chosen.append((best,cnt)); uncovered = [t for t in uncovered if not (data[t][2][best] in data[t][1] and data[t][2][best] != 0)]
print('greedy cover:', chosen)
