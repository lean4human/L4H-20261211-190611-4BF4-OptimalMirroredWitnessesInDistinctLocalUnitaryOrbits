# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal mirrored entanglement witnesses in distinct local unitary orbits

## Original statement

    Does there exist a finite quantum system with $n\ge 2$ parties, positive local dimensions $d_1,\ldots,d_n$, and two optimal entanglement witnesses $W,M$ on $H=\bigotimes_{i=1}^{n}\mathbb C^{d_i}$ with the following properties?
    
    - They are mirrors of each other, meaning that $W+M=\mu I_H$ for some real $\mu\ge 0$.
    - For every choice of unitary operators $U_i$ on $\mathbb C^{d_i}$, writing $U=\bigotimes_{i=1}^{n}U_i$, one has $M\ne UWU^\dagger$.

## Source or original work

    Seong and coauthors, Mirrored Entanglement Witnesses for Multipartite and High-Dimensional Quantum Systems. Section Six, Open Problems, item five on page twenty-one. The mirror relation is defined in Section Two, subsection B, Equation Twenty on page six.

## Definitions and assumptions

    A density matrix $\rho$ is positive semidefinite and satisfies $\operatorname{tr}\rho=1$. A Hermitian operator $A$ is an entanglement witness if $\langle v,Av\rangle\ge 0$ for every product vector $v=x_1\otimes\cdots\otimes x_n$, and $\operatorname{tr}(A\rho)<0$ for some density matrix $\rho$. The product-vector inequality is equivalent to nonnegativity on all fully separable states.
    
    A witness $A$ is optimal if, for every real $\varepsilon>0$ and every nonzero positive semidefinite operator $P$, there is a product vector $v$ with $\langle v,(A-\varepsilon P)v\rangle<0$. Trace-one normalization of the witnesses is optional in the source definition.
