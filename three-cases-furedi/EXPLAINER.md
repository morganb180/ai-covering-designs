# How much weight can intersecting sets carry?

Imagine assigning an activity to each of several groups of people. Every two groups share someone. An activity may run for a fraction of a day, but the activities involving any one person must total at most one day. What is the largest possible sum of all the activity times?

In mathematical language the people are vertices, the groups are edges, and the times form a fractional matching. Füredi predicted a precise upper bound for families on at most q²+q+2 vertices. A finite projective plane, when one exists at order q, can be modified to reach his bound. The difficult direction is showing that an arbitrary family with the same number of vertices cannot do better. Edges may have different sizes.

For 14 people the exact maximum is 23/7. For 22 it is 38/9, and for 32 it is 57/11. The reciprocals, 7/23, 9/38 and 11/57, answer a covering question: if total weight is one, how small can the heaviest person's load be? The problem links fractional optimization with the rigid geometry of finite planes. It also models how to distribute data so every pair of items can be compared in at least one place.

The constructions were known. The proposed contribution is a proof of optimality in these three unrestricted cases. We are unaware of earlier proofs in the literature examined. The order-three argument eliminates a short list of possible incidence patterns. At orders four and five, a hypothetical improvement would contain enough regularly intersecting edges to recover a plane. A price on each vertex then bounds the total weight.

Lean checks proofs about finite families with rational weights. In particular it checks both the examples attaining each value and the inequalities for all eligible families. The real case follows on paper: a strictly better real solution could be rounded down slightly to a still-better rational one. ChatGPT, Dot and Grok contributed extensively to exploration, proof development, formalization, verification and writing under Philip Morgan Brown’s direction.

The paper establishes these three cases. The general conjecture, a classification of all maximizers, and confirmation of historical priority remain outside its conclusions. The manuscript is a preprint.
