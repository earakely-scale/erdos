"""Cutting-plane search for (1) at a single proper overlap. The main replay is check.py."""
import argparse
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

import check


def solve(R, length, iterations):
    kernel = check.base
    grid = kernel.Grid(R)
    n = grid.node_count
    if not 0 <= length < n-1:
        raise ValueError("Choose a proper overlap")
    m = length+1
    nodes = np.arange(n)
    centers = np.arange(m)
    W = kernel.WEIGHTS[np.minimum(abs(centers[:,None]-nodes),kernel.WIDTH)] / kernel.DEN
    left, right = np.nonzero(np.triu(W[:,length::-1],1) > 0)
    count = len(left)
    edge = np.arange(count)
    # x_e is s times the first share; the second share times s is s - x_e.
    cap = coo_matrix((np.r_[np.ones(count),-np.ones(count)],
                      (np.tile(edge,2),np.r_[edge,np.full(count,count)])),
                     shape=(count,count+1)).tocsr()
    constraints = [cap]
    bounds = [np.zeros(count)]
    s = 7.0
    x = np.full(count,s/2)
    vectors = []
    for _ in range(iterations):
        Z = s*W.copy()
        Z[centers,length-centers] *= 0.5
        Z[left,length-right] = W[left,length-right]*x
        Z[right,length-left] = W[right,length-left]*(s-x)
        mass = grid.propose(Z)
        totals = mass.sum(1)
        u = (R-1)*mass/totals[:,None]
        product = kernel.tent_product(mass)
        energy = (u*(product*((R-1)/totals[:,None])/kernel.DEN)).sum(1)
        weight = 2*W[left,length-right]
        forward = weight*u[left,length-right]
        back = weight*u[right,length-left]
        coeff = (2*W[:,m:]*u[:,m:]).sum(1) + W[centers,length-centers]*u[centers,length-centers]
        coeff += np.bincount(right,back,minlength=m)
        matrix = coo_matrix((np.r_[-forward,back,-coeff],
                             (np.r_[left,right,centers],np.r_[edge,edge,np.full(m,count)])),
                            shape=(m,count+1))
        constraints.append(matrix.tocsr())
        bounds.append(energy-R)
        vectors.append(mass)
        result = linprog(np.r_[np.zeros(count),1.0],A_ub=vstack(constraints),
                         b_ub=np.concatenate(bounds),bounds=(0,None),method="highs")
        if not result.success:
            raise ArithmeticError(result.message)
        s = result.x[-1]
        x = result.x[:-1]
    # Any nonnegative dual mixture is valid. Integerize the LP multipliers
    # and verify (2), including the unpaired exterior terms.
    weights = np.rint(np.maximum(0,-result.ineqlin.marginals[count:])*2**24).astype(np.int64)
    weights = weights.reshape(len(vectors),m)
    total = sum(map(int,weights.ravel()))
    if not total:
        raise ArithmeticError("No positive dual weights")
    energy = F(0)
    flow = np.zeros((m,n),dtype=object)
    for a,rows in zip(weights,vectors):
        for i in np.flatnonzero(a):
            row = rows[i]
            t = int(row.sum())
            prod = kernel.tent_product(row[None,:])[0]
            energy += F(int(a[i])*(R-1)**2*sum(int(v)*int(p) for v,p in zip(row,prod)),
                        kernel.DEN*t*t)
            flow[i] += row.astype(object)*F(int(a[i])*(R-1),t)
    cost = F(0)
    w = kernel.WEIGHTS
    for i in centers:
        for j in range(max(0,i-kernel.WIDTH),min(n,i+kernel.WIDTH+1)):
            amount = flow[i,j]
            if j <= length:
                amount = max(amount,flow[length-j,length-i])
            else:
                amount = 2*amount
            cost += F(int(w[abs(i-j)]),kernel.DEN)*amount
    lower = (R*total-energy)/cost
    print(f"R={R}, overlap={length}, {len(vectors)*m} mass challenges, "
          f"exact dual lower s >= {int(lower*10**7)/10**7:.7f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row",type=int,choices=(32,100),default=32)
    parser.add_argument("--overlap",type=int,default=8)
    parser.add_argument("--iterations",type=int,default=10)
    args = parser.parse_args()
    if not __debug__ or args.iterations < 1:
        parser.error("Use positive iterations and enable assertions")
    solve(args.row,args.overlap,args.iterations)
