# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coincidence of scaling limits for symmetric quantum walks on hypercubes

## Original statement

    Ide, Konno, and Mano ask for a necessary and sufficient condition for the coincidence of the scaling limits of symmetric quantum walks on hypercubes. For shell weights $w_d(h)$ satisfying the assumptions, the increment law is $p_d(y)=w_d(|y|)/\binom d{|y|}$. Both walks start at the origin. The continuous-time walk uses $\exp(-it(I-P_d))$ for the convolution matrix $P_d$. The discrete-time walk starts in coin state $s_y=\sqrt{p_d(y)}$ and uses the reflection $2ss^*-I$ followed by the shift $(y,x)\mapsto(y,x\oplus y)$. At each dimension take the position Cesàro limits and push the two laws forward by $x\mapsto |x|/d$ to obtain $\nu_{C,d}$ and $\nu_{D,d}$ on $[0,1]$. The limiting statement is unchanged by extending the family to the finitely many dimensions below the source's range $d\ge3$.
    
    Let $\rho_{d,j}=\sum_{h=0}^d w_d(h)K_h(j)/\binom dh$ be the eigenvalue on weight-$j$ Walsh characters, where $K_h(j)=\sum_{q=0}^h(-1)^q\binom jq\binom{d-j}{h-q}$. For $0\le k\le d$ put $u=i+j$ and $v=i+k-j$ and define
    $$
    \begin{aligned}
    \Delta_{d,k}&=2^{-d}\sum_{i=0}^{d-k}\sum_{j=0}^k
      \binom{d-k}i\binom kj\, g_{d,k}(u,v),\\
    g_{d,k}(u,v)&=\begin{cases}
    \dfrac{1-\rho_{d,k}}{2(1-\rho_{d,u}^2)},&
    \rho_{d,u}=\rho_{d,v},\quad |\rho_{d,u}|<1,\\
    0,&\text{otherwise}.
    \end{cases}
    \end{aligned}
    $$
    
    Prove that for every probability measure $\pi$ on $[0,1]$, if at least one of $\nu_{C,d}$ and $\nu_{D,d}$ converges weakly to $\pi$, both converge weakly to $\pi$ if and only if $\Delta_{d,k}\to0$ for each fixed positive integer $k$.

## Source or original work

    Yusuke Ide, Norio Konno, and Shuhei Mano. Scaling Limits of Time-averaged Distributions for Symmetric Quantum Walks on Hypercubes. arXiv:2611.31635v1 (2026). §5 Discussion, printed p. 14, final paragraph before Acknowledgements.

## Definitions and assumptions

    Fix a family of nonnegative shell weights $w_d(h)$ for $0\le h\le d$ with $\sum_{h=0}^d w_d(h)=1$.
