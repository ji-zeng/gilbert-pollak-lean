# A guide to the proof of the Gilbert–Pollak inequality

Write \(M\) for the minimum spanning tree length of the terminals, \(L\) for the minimum length with extra vertices allowed, and \(\rho=\sqrt{3}/2\). The aim is \(\rho M\le L\). See [the standalone statement](Challenge.lean) for the quantifiers.

The proof replaces a minimizing tree by a collection of segments between **copies of terminals**. It assigns a vector \(w_e\) to each segment, of length \(d_e\), such that

\[
                 \sum_e d_e\|w_e\|=L .
\]

A single real parameter \(t\) selects a subset of the segments. For every \(t\), the selected edges connect the original terminals. Averaging over \(t\) bounds their cost by \(L/\rho\). The key issue is connectivity. Two distinct parts of the boundary can have the same vector label, so equality of rounded labels alone cannot decide which parts may be joined.

This guide describes the main arguments and points to their Lean implementations. All hypotheses needed by the last step are supplied in the project.

## 1. Reduce to an embedded full tree

[Branches](GPProof/Reduction.lean#L1175) and [Attainment](GPProof/Reduction.lean#L1540) reduce the network minimum to a recursive branch with a given anchor. Moving the anchor changes the infimum by at most the length of the move. For a fixed split of the terminals, minimization over the first junction can therefore be restricted to a compact ball and has a solution. There are finitely many splits. Recursion gives a minimizing branch.

If two proper subsets share a terminal and cover the set, their spanning trees can be united. Thus a split for which the two Steiner costs sum to at most \(L\) allows strong induction. [Reduction](GPProof/Reduction.lean#L1682) treats the remaining case. A local comparison in [Fermat](GPProof/Reduction.lean#L1061) moves two arms a short distance, paying for the new connecting segment. This forces pairwise angles of at least \(120^\circ\). It rules out a collapsed edge exposing four arms. The three unit vectors at each junction sum to zero. The terminal split argument also excludes terminals at internal junctions.

The result is a full tree with positive lengths, rooted at one terminal. [Embedding](GPProof/Walls.lean#L11) excludes unintended intersections by rerooting a subtree at a contact to save length. [Triangles](GPProof/Lines.lean#L986) takes care of sets of size at most three directly.

## 2. Record the tree in two geometries

The **reciprocal triangulation** records forces. The gaps between consecutive leaves in contour order have labels \((X_i,Y_i)\in\mathbb Z^2\). For a unit complex number \(u\) use the frame

\[
 v(x,y)=u\big((x-y/2)+\mathrm i\rho y\big),
 \qquad \|v(x,y)\|^2=x^2+y^2-xy.
\]

Each tree edge separates a pair of labels whose vector difference is a unit vector along the edge. A junction gives a positively oriented triangle of labels. Recursing on the two branches gives a triangulation of an abstract polygon. The development may overlap. Nonadjacent labels may coincide. For leaf positions \(p_i\), taken cyclically, cancellation at the junctions gives the work identity

\[
           \sum_i (p_{i+1}-p_i)\cdot v(X_i,Y_i)=L .
\]

See [Frame](GPProof/Reciprocal.lean#L11), [Turn](GPProof/Reciprocal.lean#L47) and [Reciprocal](GPProof/Reciprocal.lean#L138).

The **physical surface** contains the tree. Each gap is filled by a finite list of triangles. Their free boundary can visit extra copies of terminals. Along the banks, pairs of triangles are identified according to the actual tree walk. [ASSEMBLY.md](ASSEMBLY.md) explains the construction, including cases where different points develop to the same planar position. The result has interior Euclidean charts, boundary half-charts, ordered sectors at marks and precise overlap data.

[Development](GPProof/Sheets.lean#L1813), [Realize](GPProof/Sheets.lean#L1077) and [SheetMetric](GPProof/Sheets.lean#L444) provide the topology and a compatible metric. The distance is the infimum of upper bounds on developed diameters of connected sets joining the two points. Lifted straight segments are isometric. The proof also needs to lift certain circle-valued functions to real-valued functions. In [Shell](GPProof/Sheets.lean#L739) this follows by gluing the lifts on convex pieces. On a connected overlap the two lifts differ by a single integer, so one adjustment makes them agree.

## 3. Raise a height function while keeping its boundary data

On gap \(i\) take the affine function with linear part

\[
              z\longmapsto -\det(v(X_i,Y_i),z)/\rho .
\]

The constants come from moments of the leaf forces. If a tree edge from \(c\) to \(d\) lies between gaps \(i,j\) in the order of its subtree layout, the two expressions satisfy

\[
             b_j(z)-b_i(z)
              =\det\big((d-c)/\|d-c\|,z-c\big)/\rho .
\]

Thus they agree along the edge and the larger expression occurs on its own side near the edge. This defines a continuous locally convex height \(h_0\). See [Banks](GPProof/Envelope.lean#L357), especially `panel_jump` and `old_convex`.

[Envelope](GPProof/Chords.lean#L515) constructs the greatest continuous locally convex height \(h\) with the same boundary values. A maximum principle gives a uniform bound. Common chart neighborhoods give the midpoint inequalities for the supremum. Radial segments give continuity at the boundary.

Why does raising the height remove interior branching? At an interior contact with a local supporting plane, one cannot raise the plane by a small affine perturbation that increases it at the center and stays below the height on a surrounding circle. Otherwise taking the maximum inside the circle improves the envelope. At a nonaffine point take a supporting line to the contact set. The no-raise property forces both ends of a diameter on this line to be contacts. The diameter extends through overlapping charts to a maximal straight crease. See [Contact](GPProof/Envelope.lean#L977), [Crease](GPProof/Chords.lean#L11) and [MaxLine](GPProof/Envelope.lean#L668).

Such a crease cannot terminate in the interior of a straight unmarked boundary side. Two distinct open creases cannot cross. The finite set of marks and the finite local multiplicity of the development at those marks give only finitely many possible chords. [Ends](GPProof/Chords.lean#L984), [Crossing](GPProof/Chords.lean#L1361), [FiniteChords](GPProof/Chords.lean#L782) and [AffineFace](GPProof/Chords.lean#L1590) establish these facts. The combined result is `Atlas.envelope_chords` in [Subdivision](GPProof/Chords.lean#L1715).

## 4. Cut along the creases and account for work

Use the creases and exposed sides as edges. Their endpoints are marked occurrences of terminals. The dual nodes are the open faces together with separate exterior nodes for the exposed sides. This separation of exterior nodes permits a rooted dual and records the original gap on each exposed side.

The proof derives the cut properties on the actual surface. [Cocycle](GPProof/Walls.lean#L1632) and [LiftJump](GPProof/Walls.lean#L1755) construct a normalized jump across a chord using lifts. [TraceSum](GPProof/Walls.lean#L1554) computes the boundary contribution using the ordered sectors at the ends. [Chopping](GPProof/Contours.lean#L277) and [Dissect](GPProof/Contours.lean#L407) pass from individual chords to simultaneous cuts. The resulting incidence identity is used twice, for work and for connectivity.

Write the linear part on a face in the same frame as in step 3, with real coordinates \(x_f,y_f\). On exterior nodes use the original integer gap coordinates. For the edge separating nodes \(f,g\), the vector difference \(w_e=v(x_f,y_f)-v(x_g,y_g)\) is a nonnegative multiple of the corresponding oriented segment vector. The sign follows from convexity on a crease and from \(h\ge h_0\) with equality on the outer side. Thus the dot product equals \(d_e\|w_e\|\). Summing cancels all internal contributions, leaving the boundary work in step 2. See [Normal](GPProof/Envelope.lean#L584), [Pieces](GPProof/Chords.lean#L323), [Incidence](GPProof/Reciprocal.lean#L452) and [Work](GPProof/Reciprocal.lean#L742).

## 5. Round the dual coordinates with one shift

Lift \((x_f,y_f)\) to the triple \(Z_f=(x_f+c_f,y_f+c_f,c_f)\). [TreeLift](GPProof/Reciprocal.lean#L570) chooses the corrections \(c_f\) along the rooted dual. Across each edge they subtract the median of \(\Delta x,\Delta y,0\). Up to permutation the resulting differences are \(a,0,b\), where \(a\ge0\) and \(b\le0\), and

\[
                    \|w_e\|^2=a^2+b^2-ab.
\]

For each \(0\le t<1\), apply \(z\mapsto\lfloor z+t\rfloor\) to all coordinates everywhere. Keep an edge if any of the three rounded coordinates changes across it. Project the rounded triple to a pair by subtracting its third coordinate from each of the first two. Each projected coordinate differs from the original real value by strictly less than one, because the error is a difference of two fractional parts. In particular exterior integer values are fixed. Across an omitted edge the rounded pairs agree.

## 6. Distinguish repeated labels and prove connectivity

Fix one scalar coordinate and an integer \(m\). On the physical surface take the corresponding straight-line direction, chosen so the directional slope of \(h_0\) in gap \(i\) is its integer coordinate. The proof uses the following three facts.

1. Along a maximal lifted segment the initial slopes are nondecreasing and consecutive values differ by at most one. Suppose the raised height has a supporting slope \(s\) at the point under consideration with \(|s-m|<1\). Comparing the two heights at that point and at the common boundary endpoints brackets \(s\) between the first and last initial slopes. Hence some interval of the original trace has slope \(m\). All such intervals on this trace lie in one component of the row of gaps labeled \(m\).
2. This row component persists under small displacements along a path with the same supporting-slope bound. Translate a compact **interior** portion of the segment through overlapping charts. A witness may change to the gap across a parallel edge with the same index. Continuity of the endpoints on the boundary is unnecessary. See [Direction](GPProof/Envelope.lean#L256), [PhysicalLines](GPProof/Lines.lean#L11) and [LineSeparation](GPProof/Reduction.lean#L425).
3. Two row components, one for each coordinate, identify at most one common original gap. Translate the pair of row labels to zero. In the reciprocal triangulation put \(D(i,j)=X_iY_j-Y_iX_j\). At every split \(i<k<j\), positivity says \(D(i,j)<D(i,k)+D(k,j)\). The induction `flexible` in [TwoDirections](GPProof/Reduction.lean#L88) realizes arbitrary prescribed integer increments of a potential along the edges with \(D=0\). Prescribe increment \(j-i\) on the \(Y=0\) row and zero elsewhere. Along \(X=0\) the potential is constant, since no edge collapses to a point. Along \(Y=0\) the potential minus the vertex index is constant. A pair joined by paths in both rows must therefore have identical indices.

For any original gap \(k\), [Connectivity](GPProof/Reduction.lean#L591) combines the two row tests into an integer function \(\psi\) on dual nodes. It is constant across omitted edges. On exterior nodes it equals one exactly for sides of gap \(k\).

Color the marked occurrences by integers \(\chi\) constant on the kept edges. In the incidence sum each product

\[
       (\chi(\text{source})-\chi(\text{target}))
       (\psi(\text{left})-\psi(\text{right}))
\]

vanishes. The sum telescopes to the color difference of the two consecutive original marks bounding gap \(k\). Hence all originals have the same color. This is `connected_flags` in [Certificate](GPProof/Reduction.lean#L705). Projecting the marks back to terminals now gives a connecting network of cost at most the sum of the kept lengths.

## 7. Sum the cost bound

Every choice of \(t\) therefore costs at least \(M\). A kept edge contributes at least one unit of total absolute change in the rounded triple. [CommonShift](GPProof/Reduction.lean#L251) averages over the finite grid \(t=k/N\). For two numbers \(p,q\) the sum of their absolute rounded differences over this grid is at most \(N|p-q|+1\). Taking arbitrarily large \(N\) eliminates the additive error, yielding \(M\le\sum_e d_e(|a_e|+|b_e|)\).

The last pointwise estimate is exact. For \(a\ge0\) and \(b\le0\),

\[
  a^2+b^2-ab-\tfrac34(|a|+|b|)^2=\tfrac14(a+b)^2\ge0.
\]

Consequently \(\rho M\le \sum_e d_e\|w_e\|=L\). The proof uses no sampling of terminal configurations. [Inequality](GPProof/Inequality.lean#L11) joins the geometric construction to this argument and to the reduction for all finite sets. [Networks](GPProof/Inequality.lean#L81) and [audit/Transfer](GPProof/Inequality.lean#L187) give the final path and Cartesian formulations.
