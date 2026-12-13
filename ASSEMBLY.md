# From the tree to the pasted triangles

The result of this construction is the theorem [`pasting`](GPProof/Inequality.lean#L11). It supplies the entire structure `Plans.Geometry` required by [GilbertPollak](GPProof/Comparison.lean#L11). The essential distinction is between a point of the glued space and its coordinate in the plane. A planar coordinate may have multiple distinct preimages.

## What the proof needs

Take an embedded balanced full tree with terminal set \(P\), rooted at a terminal. Write \(S\) for its union of segments. The reciprocal drawing gives a cyclic ordering \(p_0,\ldots,p_n\) of the terminals. Gap \(i\) lies between \(p_i\) and the next terminal. We want an abstract space tiled by Euclidean triangles, with a planar coordinate map on it. Two different points may have the same coordinate. In particular a boundary mark at a copy of a terminal can lie over the same coordinate as an original leaf in a different part of the space.

The construction is finite. It avoids questions about shortest paths in a covering space of the plane cut along the tree. There is no search over terminal configurations.

## Construction

### 1. Follow the tree with the gap on the left

[Construction](GPProof/Contours.lean#L2681) supplies a bank path from the **next** terminal \(s\) back to the **current** terminal \(t\). This direction matters. The eventual exposed boundary travels from \(t\) to \(s\).

For planar points write \([a,b,x]=\det(b-a,x-a)\). At a current turn \(a,b,c\), the angle under consideration consists of points with both \([a,b,x]>0\) and \([b,c,x]>0\). The turn is positive. Near \(b\) the open angle contains no point of \(S\). Along the relative interior of each of the two current sides, all sufficiently nearby tree points lie on the supporting line. These are the fields of [`Corner`](GPProof/Contours.lean#L1169). The initial bank also has nonzero edges in \(S\) with no terminal in their relative interiors.

### 2. Remove a triangle or insert a terminal

[Fill](GPProof/Contours.lean#L1728) proves termination by induction on the remaining path length, with a second induction on the number of terminals in the open angle.

* With a single turn left, take triangle \(abc\). Otherwise the path continues through \(d\).
* Consider height \(h(x)=[c,a,x]\). If some tree point in the angle has positive height, maximize this height on the closure of the tree points in the angle. At a positive maximum, clearance along the sides and vacancy near \(b\) keep the maximizer in the open angle. Break ties by maximizing \([a,b,x]\). A nonterminal maximizer would allow motion along its level line, increasing the tie-breaking coordinate. Thus a terminal \(z\) realizes the maximum. See [ObstacleLaw](GPProof/Contours.lean#L1812) and [ObstaclePeak](GPProof/Contours.lean#L1363).
* If no tree point in the angle has positive height but the open base \(ac\) contains a terminal, choose that terminal at height zero. In either terminal case, insert triangle \(abz\), record \(z\) on the outside path, and continue at \(z,b,c\). The new angle lies in the old one and excludes \(z\). The open segment from \(b\) to \(z\) is strictly higher than the bound in the angle. This gives clearance. See [ObstacleChoice](GPProof/Contours.lean#L1491) and [ObstacleStep](GPProof/Contours.lean#L1571).
* Otherwise the open base is terminal-free. The local maximum principle gives clearance along it. The next edge \(cd\) cannot enter the positive-height part of the angle. The new turn at \(a,c,d\) is nonnegative. For a strict turn remove triangle \(abc\) and continue with the shorter path. If the turn vanishes, [ObstacleFlat](GPProof/Contours.lean#L1640) proves that the residual path closes as \(a,b,c,a\). A single triangle fills it without another outside side.

Each insertion uses a fresh occurrence. The residual closing triangle is handled explicitly. The procedure only needs positively oriented triangles that fit together intrinsically. Overlap between distant planar images is allowed.

### 3. Number the occurrences and glue

Write the path as \(s,b,\ldots,t\). In [`Gap.Plan`](GPProof/Comparison.lean#L11), the list `inner` follows \(b\) and ends at \(t\). The list `outside` follows \(s\) on the opposite path and also ends at \(t\). Put \(m=|\mathrm{inner}|\) and \(j=m+|\mathrm{outside}|\). Then \(b\) has slot 0, \(t\) has slot \(m\) and \(s\) has slot \(j\).

| Oriented slots | Role |
| --- | --- |
| \(j\to0\) and \(k\to k+1\) for \(0\le k<m\) | Bank along the tree |
| \(k\to k+1\) for \(m\le k<j\) | Exposed boundary |
| Other triangle sides | Diagonals of this gap |

[`Ears`](GPProof/Sheets.lean#L1966) proves positivity, the face count and the directed-side incidence rule. Each directed pair appears at most once. A directed side has no reversed mate in its gap exactly when it is on the listed perimeter. [`Plan.bank_fan`](GPProof/Comparison.lean#L11) checks that the actual numbered triangles incident to an internal bank slot have the sector certificate of [Fan](GPProof/Sheets.lean#L869). Their closed angular sectors cover the required angle and their open sectors are pairwise disjoint.

[`Plans.Match`](GPProof/Comparison.lean#L11) pairs reversed slots within one gap. Across two different gaps it pairs only bank sides with reversed planar endpoints. At each planar coordinate take the equivalence relation generated by these pairings on the incident triangles. [`Pasting.linked_iff`](GPProof/Sheets.lean#L1966) proves that a cut test computes exactly the same relation as a finite path of elementary identifications. For a fixed cut the set of coordinates where it is crossed is a finite union of closed sets. Intersecting these tests proves closedness of the resulting seams.

The resulting point stores its coordinate and the class of incident triangles. Lean constructs the finite family of convex tiles `G.sheets`, the gap predicates `G.gap`, and the point type `G.Point`. The inputs to this construction exist for every embedded tree in the reduction by `Reciprocal.planned`.

### 4. Local consequences

[GluedSides](GPProof/Comparison.lean#L690) works on the prescribed quotient.

* `bank_step` checks that every side labeled as a bank is a genuine step of the initial trail. `crossing` tests the class of incident tiles with a specified gap label. If two gap labels occur at a point, at least one elementary cross-gap pairing occurs **at that point**. Hence `meet_on_tree` places the developed coordinate on the tree.
* `outside_terminals`, `exposed_single` and `exposed_label` check endpoints and the uniqueness of the incident tile and gap along an open exposed side. An open side point lies on no other side of its own triangle. Leaving that triangle in its equivalence class would therefore require a pairing of the exposed side, which the perimeter rule rules out.
* `side_local` uses barycentric coordinates to identify the triangle near an open edge with its inward closed half-plane. `exposed_half` gives the resulting half-disk test. For a matched pair with unique opposite partners, `paired_tiles` and `paired_full` prove the two-tile and full-disk tests. The proof uses the opposite half-planes and verifies that the two copies of their common line agree locally. For matched diagonals within a single gap, `diagonal_only` and `diagonal_full` discharge the uniqueness condition by directed-side counting.
* `face_full` supplies a full disk at every point strictly to the left of the three oriented sides of its tile. A cut separating the tile from the other triangles rules out any other incident tile at the point.

The proof uses the coordinate window obtained from a tiling in [Stars](GPProof/Comparison.lean#L348). For the polar charts below it builds the actual ordered sectors directly.

### 5. Keep the tree walks when choosing the plans

There is freedom in choosing a family of fillings. The key is to retain the exact lists of tree vertices visited by the banks. This avoids having to reconstruct a tree walk from an arbitrary path satisfying local conditions.

[TraceDef](GPProof/Trace.lean#L90) and [TreePaths](GPProof/Trace.lean#L153) record the walks recursively. At a fork with indices \(i<k<j\), the stem lies between labels \(i,j\), and the children between \(i,k\) and \(k,j\). The walk at the split visits the common vertex once. [TracePlan](GPProof/Trace.lean#L1948) proves `Reciprocal.traced_plans`. It calls the filling construction on these very lists and records their equality with the banks of the chosen plans in `Follows`.

[TraceEdges](GPProof/Trace.lean#L502), [TraceJunction](GPProof/Trace.lean#L826) and [TraceTurns](GPProof/Trace.lean#L2251) relate the occurrences to the reciprocal layout. Each directed step has an opposite occurrence. At a junction the three ordered turns are exactly the turns of that fork. [TraceMeet](GPProof/Trace.lean#L1161) shows that any two distinct walks visiting a common vertex traverse a common edge in opposite directions there. This also covers a leaf, where only two walks can occur. [MeshPairs](GPProof/Trace.lean#L2041) transfers these facts to the numbered slots, giving simplicity within each bank and the pairing rule for bank sides.

### 6. Determine which occurrences are identified

[MeshBase](GPProof/Trace.lean#L11) defines `Slot` using the actual corner of a lifted triangle. The interior is the complement of all **closed** exposed sides. The regularity assertion `Regular` requires each numbered slot to have a well-defined point. Different slots of a single gap must give different points. Two gaps may share a vertex only on their banks, and their bank vertices with the same coordinate must agree.

[MeshOrder](GPProof/Trace.lean#L1495) orders the incident triangles at a slot using the ear decomposition. Adjacent triangles in that order agree along the intervening ray. [MeshFaces](GPProof/Trace.lean#L1777) tracks corner occurrences through the generated equivalence relation. A nonbank occurrence retains its gap and slot number. Thus an inserted copy of a terminal cannot become identified with another copy solely because of its planar position. For bank vertices the common edge from step 5 gives the required identification. [MeshRegular](GPProof/Trace.lean#L2183) combines the two arguments.

[MeshDarts](GPProof/Trace.lean#L1285) handles open sides using the uniqueness of their opposite partners. [TraceContact](GPProof/Trace.lean#L2367) proves that the only intersections of distinct gaps are the prescribed common closed tree sides. At a vertex the common-edge property rules out any incidence between two gaps that merely touch without sharing such a side.

### 7. Check the interior charts and the boundary order

[ThreeAngles](GPProof/Sectors.lean#L11) proves that the three closed sectors of a balanced fork cover the plane and have disjoint open interiors. [MeshCone](GPProof/Sectors.lean#L104) and [JunctionFan](GPProof/Sectors.lean#L2067) combine this with the sector certificates from step 3. [ConeTiling](GPProof/Sectors.lean#L261) treats contacts on the rays by approximation from open cones and the two-tile description of open matched sides. This gives a disk chart at a junction. Together with the face and edge cases, [MeshLocal](GPProof/Sectors.lean#L2303) obtains charts throughout the interior. Finiteness and closedness allow the chart to be shrunk until every triangle and closed side meeting the neighborhood is incident at its center.

[MeshBoundary](GPProof/Sectors.lean#L765) uses the exposed slots to define the marks and the outgoing side at each mark. The walk in each gap starts at its original terminal and ends at the next original terminal, visiting inserted copies in order. Opposite bank edges are glued, so at an original terminal the two orders of corners join into a single ordered list. [MeshOrderLink](GPProof/Sectors.lean#L1839) proves the resulting order at every mark.

For a positive triangle \(xyz\), [SingleSector](GPProof/Sectors.lean#L1196) parametrizes directions at \(x\) by normalizing \(v(t)=(1-t)(y-x)+t(z-x)\). For \(t<w\) the determinant of \(v(t),v(w)\) is \((w-t)[x,y,z]>0\). [MeshLink](GPProof/Sectors.lean#L1376) assigns consecutive subintervals to these sectors and glues them in the lifted space. This parametrization allows the developed directions to wind more than once. [MeshBoundaryCharts](GPProof/Sectors.lean#L2404) constructs the polar charts and verifies the half-plane charts and signs along actual exposed sides.

### 8. Check the overlaps and assemble

[MeshStack](GPProof/Sectors.lean#L465) restricts tiles to the interior and reverses the ear removals. Each attachment meets the earlier union in precisely the retained part of one diagonal. Removing exposed faces and vertices preserves the needed convexity. [BankSupport](GPProof/Sectors.lean#L2205) proves one-sided support near a bank, including at the internal vertices. [GapJoin](GPProof/Sectors.lean#L2474) supplies the common interval, the corresponding subtree layout and both support inequalities. [JunctionFan](GPProof/Sectors.lean#L2067) also gives the three-way intersection at a fork.

Finally [Inequality](GPProof/Inequality.lean#L11) constructs `Plans.buildGeometry` with these charts, boundary walks, overlaps and contacts. Applying it to `Reciprocal.traced_plans` proves `pasting : PastingLemma`. Its consequence `assembly : AssemblyLemma` enters the existing reduction to the Gilbert–Pollak inequality. In particular the proof needs only one suitable choice of plans for each embedded layout.
