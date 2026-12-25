# From witnesses to clauses

Here is the assignment for [generate.cpp](generate.cpp), with the geometric notation of [the proof](../paper/main.tex). Only the forward implication is needed. For any proposed failure, the names in the relevant row have a simultaneous assignment satisfying every emitted clause. It is immaterial whether arbitrary satisfying assignments of weaker rows would be realizable in the plane.

## Names and case keys

There are at most 56 names. Different names may represent the same actual point. Every name has an assigned point. The flags `st` and `en` mark known start and end roles of six-cups. They need not exhaust those roles. Each marked point has a label with positive second digit in that role. This holds even for the additional extremities of a full witness path, since it is selected among live cups at a stage without free deletions, or has endpoints inherited from such cups.

`addframe` uses x,q,y,p as in the proof, giving x,y start roles and q,p end roles. In move b it may include the middle four points of x→q in `mid`. Move c does this for y→p. Two additional witnesses are available in each case.

| Move | Cup `zz` ends at | Cup `ff` begins at |
|---|---|---|
| a | q | y |
| b | p | y |
| c | q | x |

At b these two witnesses survive deleting q. At c they survive deleting y. The names `pen` and `sec` are the respective penultimate and second vertices on these two cups. Full frames include the whole two cups, as well as every applicable `mid` vertex. The mode digit is first in each key. Outside full frames, bit 1 retains `pen,sec` and bit 2 retains the applicable `mid` vertices. Otherwise these optional witnesses need not be named.

* P follows the mode digit by the four successive events. The last frame is full. Bit 4 makes the third full too.
* S follows the digit by the preceding events, an underscore, a list of shared labels and two underscores. Each l requests one common start label and each r one common end label. For each slot choose a cup on each strict side with that label in that role. Labels in the same role must be different across slots. Retain the first such cup on each side, or an arbitrary strict cup if there are no slots. Subsequent slots retain just the named endpoint unless bit 4 requests whole cups. This bit is used only if at least one slot is present.
* T,D,C use the next four characters for the two strict path counts, the H witness code and the upper bound on selected labels. H codes 0,1,2 select no witness, one ending at H, or one starting there. The sole F in place of a numerical bound is read as the character difference F minus 0, larger than twelve, hence imposes no constraint. The rest before any + lists preceding events. D and C add `dense` clauses. C uses flag L or R for the cycle side. D flags d,f are explained below.

`first,last,stop` give half-open name ranges. The frame itself is first through last−1. The later live witnesses run from last through stop−1. This convention does not force them to remain live after their own stage.

## Ordering and turns

Literal 1 is true and −1 is false. `add` and `clause` omit clauses containing the true literal and omit false literals from the remaining clauses. The first input clause fixes 1.

Assign `L[i][j]` precisely for i<j chronologically. This is unrelated to the label L. Assign `eq` to equality. Assign `s[i][j][k]` the sign in increasing chronological order, independent of the order of the arguments, setting it true when actual points coincide. Equal points therefore agree on all incident signs. In `order` some comparisons are constants by the chosen path and event orders. The rest obey trichotomy, transitivity and substitution. In particular, after a, all later names are strictly after x. At b, every such name is after q. At c all are before y. The chord at a and the upper-corner inequalities at b,c apply to every selected point that was live then.

`pairpay` uses only nonfinal a frames. If either extreme label is 33, the other extreme's label in its own role is absent from all later witnesses and all are strictly before p. Both cannot be 33 in this paid, nonterminal case. This uses the simultaneous deletion of x,p proved for a.

## Rank and chain variables

Color 0 denotes cups and 1 caps. `I(i,j,c,r)` means that the ambient incoming chain rank in color c on edge i,j is at least r. `O` means the outgoing version. All are false if the edge is not strict. At threshold one they equal the order literal. Thresholds 6 for cups and 5 for caps are false. Each pair of incoming and outgoing ranks sums to at most 6 or 5 respectively. The rank flags agree at equal names.

For i<j<k turning in color c the incoming c rank increases strictly from i,j to j,k and cannot decrease from i,j to i,k. In the latter case replacing j by k keeps the last turn, by the four-sign rule. The incoming opposite rank at i,k cannot exceed that at i,j by the same rule. Reflect for outgoing ranks. Nonextension at a start j gives outgoing cap rank at least two on i,j and incoming cap rank at most three. Reflect at an end i. Assign `live[j][k]` true if a selected predecessor makes a positive triple with j,k. This variable has no subsequent restrictive use.

The remaining chain flags use genuine ambient chains on the indicated endpoints and last edge.

| Flag | Meaning when true |
|---|---|
| A[i][j][k][c] | Four-chain of color c from i ending j,k |
| W[i][k][c] | Four-chain of color c from i to k |
| U[i][j][k] | Five-cup from i ending j,k |
| V[i][k] | Six-cup from i to k |

These are existential conditions, including unnamed intermediate points. Set them false when the required comparisons fail. The clauses of `ranks` and `paths` now assert the four-sign rule, chain extensions along consecutive turns, the six-cup chord condition and the impossibility of a four-chain opposite a five-chain. This interpretation of V permits an incomplete x→q or y→p frame.

## Diagrams and labels

Assign `before[i]` if any marked end is strictly before i, and `after[i]` if any marked start is strictly after i. The four-cap implication of `edge` is the edge fact in the proof and its reflection. It applies to ambient cups irrespective of when the marked roles occur.

In `young`, `pin(0,i,r,e)` means that some one ambient edge into i has both cup rank at least r and cap rank at least e. With first argument 1 use outgoing ranks on a common edge from i. The indicated cells are closed downward. An incoming pin at i forces every edge from i to have incoming cup rank greater than r or incoming cap rank greater than e, according to the actual turn. Conversely incoming cup rank at least r+1 on i,j gives cell (r,1) at i by dropping j. The cap version gives (1,e). Reflect these rules for outgoing pins. Opposite cells (r,e) and (6−r,5−e) at the same point cannot both occur. The joining turn would give at least six cup edges or five cap edges.

At a marked start incoming (2,1) is present and (1,4) absent. Outgoing (5,1) is present. Incoming (4,3) at i is impossible if `after[i]` holds, since the edge would have outgoing cap rank at least three and incoming cap rank at least three. Reflect at ends and for `before`.

`tag` is exact equality of the heights in columns 1 and 2 with the respective digits. In `repeated` set just the selector for the actual common label. The allowed lists and required cup ranks follow from the proof of moves a,b,c. `exacttag` restates the two height equalities, the upper bounds on incoming ranks and their implications for outgoing edges. In particular if h is the first height then an edge from the point has incoming cap rank at most h+1 by dropping its last endpoint. `fixed` adds the specified cup turns and retained edge ranks, and the special ranks at a.

## The split clauses

Both types of split have a live upper corner H. Thus every retained left name, H, and every retained right name in that order form a negative triple. All selected cups have positive triples.

For S the rest of `prefixfixed` uses the first digit 3 at strict left ends and strict right starts, and the positive turns e,i,H after a strict left end and their reflections, as justified in the path section of the proof. Each shared role label is therefore 31,32 or 33. It forces a cup rank of at least three between its two chosen occurrences by equality of their labels. The rank is incoming for starts and outgoing for ends.

For T,D,C the right paths are indexed in reverse chronological order, keeping colors unchanged. All statements below in left-path notation apply there with ranks reflected. `splitorder` indexes the selected paths by their distinct starts in this local convention. The sorting in the proof ensures that strict ends and penultimates agree in their relative order, which need not be the order of starts. The turns among distinct penultimates and H, the first pairs at starts with h=3, the distinctness conditions on c and z and the cross-turn clauses at shared internal positions are all the path properties proved there. When present, `ext` is an arbitrary witness through H. It only contributes cup turns, live names and endpoint roles, with no disjointness requirement against the strict paths.

In `tagbudget` mark exactly the role labels on the selected paths, including `ext` if present. The prefix names are excluded. Clauses forbid any set of limit+1 markers. In C the budget 9 is harmless, since at most four labels are used on the cycle and two on its opposite path. `cycle` itself requires each occurring label on the specified side to occur at least twice and at most twice. The roles are exchanged for right paths.

For D and C, `any` and `same` record ordinary disjunction and equality of role labels. The extra implications of `dense` use the following facts.

* A strict penultimate cannot be a strict end. A high start's second vertex cannot itself be a start. If a strict end precedes b then D(b,c)≥3, by the reflected edge fact applied to the five-cup starting b,c.
* Two distinct paths with equal start labels and equal end labels have disjoint open intervals. Write x<t for their starts, f,g for their respective ends. If t<f<g then both turns of x,t,f,g are positive by the two cup chords. The ranks I(x,t)≥3 and O(f,g)≥3 would yield a seven-cup. If t<g<f, use the chord of x→f in the four-name calculation for a, with q=g and y=t, which forces g<t. Equality t=f is allowed. The order and distinctness of endpoints rule out all other overlaps.

Flag d activates `degrees`. Boolean markers give the disjunctions of their labels among all selected roles. The predecessor argument in the proof yields a lower bound equal to the numerical budget and also a second occurrence for every label on a path that can be dropped. The single path of a one-path side and any H witness are protected.

### Flag f

When four paths are selected on the right, their second vertices in chronological order are distinct. This follows from the distinct penultimates property for reversed paths. In `fans(0)` mark i,j active exactly when a retained name h on that strict side gives h<i<j and [h,i,j] positive. The following lemma proves the exclusion. Mirror it for `fans(1)`.

**Lemma.** Suppose there are at least four distinct second vertices on live six-cups strictly right of H. No live four-cup Y,a,b,c strictly left of H satisfies D(a,b)≥3 and D(b,c)≥2.

Take any five-cup X,x₁,…,x₄ on live right points. Then [b,X,x₁] is negative, since a six-cup across H is impossible. Hence [a,b,X] is positive or a four-cap ending a,b appends X,x₁. For a right second vertex A let p_A denote an associated start. Nonextension makes Y,H,p_A,A and c,H,p_A,A caps.

No such A starts a six-cup on live right points. Otherwise its first follower X would give [p_A,A,X] negative. The five-cap Y,H,p_A,A,X would oppose the four-cup Y,a,b,X just established.

We have [b,c,A] negative, or Y,a,b,c,A opposes Y,H,p_A,A. For A<B also [b,A,B] is negative, by the same argument with the five-cup Y,a,b,A,B opposite the four-cap ending at B. Take u<b with [u,b,c] negative. Thus u,b,c,A and u,b,A,B are four-caps. A five-cap cannot end with two right seconds, since the first would prepend to the five-cup beginning at the second and would start a six-cup on live right points. Consequently [c,A,B] and every [A,B,C] for A<B<C are positive. Four such vertices A<B<C<D now give the five-cup c,A,B,C,D opposite c,H,p_D,D. This contradiction proves the lemma.

The witnesses of the rank bounds can be anywhere in the ambient configuration. Only the four-cup and the stated right cups require live points. Earlier payment witnesses never supply an active turn in this rule.

## Input filtering

`emit` counts clauses after simplification of the two constant literals. With no list supplied it emits every input. With a list supplied it writes precisely those input numbers, retaining all variable allocations and the numbering of the candidate clauses. Since the assignment above satisfies every clause, refuting even a subset suffices. [verify.py](verify.py) extracts the referenced input numbers from each LRAT, keeps clause 1 as well, and renumbers only these input references. It leaves the derived clause numbers unchanged. The project checker then verifies each unit-propagation derivation through the empty clause.
