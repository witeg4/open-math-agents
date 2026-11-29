# Rooted orientable maps with one vertex and one face

The root dart fixes a cyclic labeling of all darts around the unique vertex. The Lean statement counts fixed-point-free involutions whose face traversal visits every dart. It states the factorial and odd-product formulas for every genus. The assignment asks for a formal statement, so the theorem body is left for proof.

The independent enumeration fixes a pairing one edge at a time. When every dart has a partner, it traverses the face of the root and checks whether its length equals the number of darts.

| Genus | Pairings | Maps with one face |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 3 | 1 |
| 2 | 105 | 21 |
| 3 | 10,395 | 1,485 |
| 4 | 2,027,025 | 225,225 |

[OEIS A035319](https://oeis.org/A035319)

Chapuy, Féray and Fusy give the Harer–Zagier recurrence in Proposition 8. When a genus-g unicellular map has 2g edges, Euler's formula forces one vertex. With fewer edges such a map would have at most zero vertices. The recurrence therefore specializes to

    (2g+3)a(g+1) = (2g+1)(4g+1)(4g+3)a(g).

Starting from a(0)=1, Recurrence.lean proves that any sequence satisfying this recurrence satisfies both closed formulas, including the factorial factorization needed to pass between them. The Lean proof takes the recurrence as a hypothesis. The paper proves it for unicellular maps. [Chapuy, Féray and Fusy, Proposition 8](https://arxiv.org/pdf/1202.3252)

The statement passed the project's statement checker. The separate recurrence proof passed the Lean kernel with propext, Classical.choice and Quot.sound. Compile the enumeration with a C++17 compiler and run it to reproduce the five rows.
