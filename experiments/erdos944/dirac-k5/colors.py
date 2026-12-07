import sys
n=17; S={1,3,4,5}
D={s%n for s in S}|{(-s)%n for s in S}
adj=lambda i,j: (j-i)%n in D
def color(vs,k):
    col={}
    def rec(t):
        if t==len(vs): return True
        v=vs[t]
        for c in range(k):
            if all(not(adj(u,v) and col[u]==c) for u in col):
                col[v]=c
                if rec(t+1): return True
                del col[v]
        return False
    return col if rec(0) else None
c5=color(list(range(17)),5); print("c5",[c5[i] for i in range(17)])
print("c4 all", color(list(range(17)),4))
c4=color(list(range(16)),4); print("c4 minus16",[c4[i] for i in range(16)])
for s in sorted(S):
    # remove edge 0-s
    adj0=adj
    def adjd(i,j,s=s): return adj0(i,j) and {i,j}!={0,s}
    adj=adjd
    print("minus edge",s, color(list(range(17)),4))
    adj=adj0
