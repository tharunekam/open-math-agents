# MO264127 R1.H2: zero-reserve subcase (ordinary mathematics only)

Fix d >= 8. Write k=d-m. For 1 <= m <= d and x >= 0, define F_m(x,t), t >= 0, by the following finite continuous-time process. There are k susceptible vertices and a target. Each susceptible receives independent external infection marks of rate x. Each ordered pair of distinct susceptible vertices has independent transmission marks of rate 1; such a mark transmits infection if its source is infected. Each susceptible has independent rate-1 marks transmitting its infection to the target. A further independent rate-m process infects the target directly. F_m(x,t) is the probability the target remains uninfected through t. All infections persist. For k=0 this is exp(-dt).

Condition on all transmission marks, including the susceptible-to-target marks, in [0,t]. For each susceptible v, let B_v be the set of seed times s in [0,t] from which an infection at v can reach the target by a time-respecting path of these marks. Almost surely there are finitely many marks, so B_v is measurable. Target infection from external seeds occurs exactly when some seed belongs to its B_v: tracing infection backwards through the finite ordered marks produces a path from an individual seed. Put L=sum_v |B_v|, with Lebesgue length, so 0 <= L <= kt. Independence of external seeds and the direct target process gives

F_m(x,t)=exp(-mt) E[exp(-xL)].

For each fixed t this is decreasing and convex in x, by the corresponding pointwise properties of exp(-xL). Also F_m(x,t) >= exp(-dt): the event of no direct target marks and no marks from any of the k susceptible vertices to the target has exactly that probability.

First-jump decomposition gives F_d(x,t)=exp(-dt), F_m(x,0)=1, and, for m<d,

F_m(x,t)=exp(-(m+kx)t)+integral_0^t exp(-(m+kx)(t-s)) kx F_{m+1}(x+1,s) ds.

Indeed the first event that changes the initial state is direct target infection at rate m or infection of a susceptible at total rate kx. After a susceptible is infected, each remaining susceptible gains one independent rate-1 source and the target gains one rate-1 source. Thus the latter transition has parameters (m+1,x+1). The formula also holds for x=0. Downward induction on m establishes continuity and differentiation gives F'_m=-(m+kx)F_m+kx F_{m+1}(x+1,t).

Define V on valid H2 states as follows, independently of r0: if e=0 and m<d, use F_m(r1/k,t); if m=d or e>0, use exp(-dt). Values outside valid states and at negative t can be arbitrary. This is continuous on [0,infinity) for every valid state, satisfies the terminal bound with equality, and is constant in r0. Every valid value is >= exp(-dt).

For e>0, all positive-rate successors in the registered Bellman inequality are valid: the m+1 constraint is explicit, and the m-preserving successor has r1+c+(e-c)=r1+e since c<=e. Their values are >=exp(-ds). With lambda=m+r1+r0, the right-hand side is therefore >= exp(-lambda t)+integral_0^t exp(-lambda(t-s))(r1+r0)exp(-ds) ds. This dominates exp(-dt) by integrating the differential inequality (-d+lambda)exp(-ds) <= (r1+r0)exp(-ds), since m<=d.

For e=0, sum w_i=0 forces every w_i=0, and c<=e forces c=0. The m-preserving successor has exactly the same value V, regardless of its r0. For k=1 the m+1 successor is terminal, so the required differential inequality follows directly from the equation for F_m. For k>1 and r1=0 every a_i=0 and the same conclusion holds. Otherwise set p_i=a_i/r1 and x_i=(r1-a_i+du_i)/(k-1). Natural subtraction is exact since a_i<=r1. The weights sum to one. Using du_i<=k-1 and sum a_i^2>=r1^2/k (Cauchy-Schwarz),

sum_i p_i x_i <= (r1+k-1-(sum_i a_i^2)/r1)/(k-1) <= r1/k+1.

Convexity followed by monotonicity now gives

sum_i a_i F_{m+1}(x_i,t) >= r1 F_{m+1}(sum_i p_i x_i,t) >= r1 F_{m+1}(r1/k+1,t).

Consequently the differential equation for F_m implies V' <= -lambda V + sum_i a_i V_child_i + r0 V_same. Since V(0)=1, multiplication by exp(lambda t) and integration prove exactly the registered integral inequality. This verifies the first four clauses of H2 for all valid states, including positive e.

Finally F_m(m,t)=f_m(t) for 1<=m<=d: both families have initial value 1, the same terminal function, and the same triangular differential equations. Downward induction proves equality, since at each step the difference solves g'=-m(d-m+1)g with g(0)=0. When e=0, the registered initial constraint r1<=d-1 implies r1/(d-1)<=1. Therefore V(1,r1,d-1-r1,0,t)=F_1(r1/(d-1),t)>=F_1(1,t)=f_1(t).

This proves the complete restricted initial assertion for e=0 with a witness satisfying every other H2 clause globally. It does NOT prove H2: the final initial assertion for e>0 remains missing. The explicit witness uses exp(-dt) for positive e, which is too small there. No claim of novelty relative to unreviewed prior research, Lean verification, independent review, target lease, or catalog closure is made.
