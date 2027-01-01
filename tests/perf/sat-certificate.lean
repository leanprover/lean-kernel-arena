import Lean

/-!
A checker for LRAT certificates, run by the kernel on the certificate that CaDiCaL gives for a
formula that says that 6 pigeons fit into 5 holes. The clause `x ∨ ¬y` is the list
`[2 * x, 2 * y + 1]`; the clauses are kept in a binary trie of depth 12, by number, and the
literals that are false in a step are the bits of one number.
-/

inductive T where
  | empty
  | leaf (c : List Nat)
  | node (l r : T)

def T.set (v : T) : Nat → Nat → T → T
  | 0, _, _ => v
  | d + 1, k, .node l r => match Nat.beq (Nat.land k 1) 0 with
    | true => .node (set v d (Nat.shiftRight k 1) l) r
    | false => .node l (set v d (Nat.shiftRight k 1) r)
  | d + 1, k, _ => match Nat.beq (Nat.land k 1) 0 with
    | true => .node (set v d (Nat.shiftRight k 1) .empty) .empty
    | false => .node .empty (set v d (Nat.shiftRight k 1) .empty)

def T.get : Nat → Nat → T → Option (List Nat)
  | 0, _, .leaf c => some c
  | d + 1, k, .node l r => match Nat.beq (Nat.land k 1) 0 with
    | true => get d (Nat.shiftRight k 1) l
    | false => get d (Nat.shiftRight k 1) r
  | _, _, _ => none

inductive Step where
  | add (id : Nat) (clause hints : List Nat)
  | del (ids : List Nat)

def neg (l : Nat) : Nat := Nat.xor l 1
def isFalse (f l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight f l) 1) 1
def assign (f l : Nat) : Nat := Nat.lor f (Nat.shiftLeft 1 l)

inductive Scan where
  | conflict
  | unit (l : Nat)
  | stuck

def scan (f : Nat) : List Nat → Option Nat → Scan
  | [], none => .conflict
  | [], some l => .unit l
  | l :: ls, u => match isFalse f l, u with
    | true, u => scan f ls u
    | false, none => scan f ls (some l)
    | false, some _ => .stuck

def rup (db : T) : List Nat → Nat → Bool
  | [], _ => false
  | h :: hs, f => match T.get 12 h db with
    | none => false
    | some c => match scan f c none with
      | .conflict => true
      | .unit l => rup db hs (assign f (neg l))
      | .stuck => false

def run : List Step → T → Bool
  | [], _ => false
  | .del ids :: ss, db => run ss (ids.foldl (fun db i => T.set .empty 12 i db) db)
  | .add i c hs :: ss, db => match rup db hs (c.foldl assign 0), c with
    | false, _ => false
    | true, [] => true
    | true, _ => run ss (T.set (.leaf c) 12 i db)

def load : Nat → List (List Nat) → T → T
  | _, [], db => db
  | i, c :: cs, db => load (Nat.succ i) cs (T.set (.leaf c) 12 i db)

def checkProof (cnf : List (List Nat)) (proof : List Step) : Bool := run proof (load 1 cnf .empty)

def cnf : List (List Nat) := [[nat_lit 2, nat_lit 4, nat_lit 6, nat_lit 8, nat_lit 10],
  [nat_lit 12, nat_lit 14, nat_lit 16, nat_lit 18, nat_lit 20],
  [nat_lit 22, nat_lit 24, nat_lit 26, nat_lit 28, nat_lit 30],
  [nat_lit 32, nat_lit 34, nat_lit 36, nat_lit 38, nat_lit 40],
  [nat_lit 42, nat_lit 44, nat_lit 46, nat_lit 48, nat_lit 50],
  [nat_lit 52, nat_lit 54, nat_lit 56, nat_lit 58, nat_lit 60],
  [nat_lit 13, nat_lit 3],
  [nat_lit 23, nat_lit 3],
  [nat_lit 23, nat_lit 13],
  [nat_lit 33, nat_lit 3],
  [nat_lit 33, nat_lit 13],
  [nat_lit 33, nat_lit 23],
  [nat_lit 43, nat_lit 3],
  [nat_lit 43, nat_lit 13],
  [nat_lit 43, nat_lit 23],
  [nat_lit 43, nat_lit 33],
  [nat_lit 53, nat_lit 3],
  [nat_lit 53, nat_lit 13],
  [nat_lit 53, nat_lit 23],
  [nat_lit 53, nat_lit 33],
  [nat_lit 53, nat_lit 43],
  [nat_lit 15, nat_lit 5],
  [nat_lit 25, nat_lit 5],
  [nat_lit 25, nat_lit 15],
  [nat_lit 35, nat_lit 5],
  [nat_lit 35, nat_lit 15],
  [nat_lit 35, nat_lit 25],
  [nat_lit 45, nat_lit 5],
  [nat_lit 45, nat_lit 15],
  [nat_lit 45, nat_lit 25],
  [nat_lit 45, nat_lit 35],
  [nat_lit 55, nat_lit 5],
  [nat_lit 55, nat_lit 15],
  [nat_lit 55, nat_lit 25],
  [nat_lit 55, nat_lit 35],
  [nat_lit 55, nat_lit 45],
  [nat_lit 17, nat_lit 7],
  [nat_lit 27, nat_lit 7],
  [nat_lit 27, nat_lit 17],
  [nat_lit 37, nat_lit 7],
  [nat_lit 37, nat_lit 17],
  [nat_lit 37, nat_lit 27],
  [nat_lit 47, nat_lit 7],
  [nat_lit 47, nat_lit 17],
  [nat_lit 47, nat_lit 27],
  [nat_lit 47, nat_lit 37],
  [nat_lit 57, nat_lit 7],
  [nat_lit 57, nat_lit 17],
  [nat_lit 57, nat_lit 27],
  [nat_lit 57, nat_lit 37],
  [nat_lit 57, nat_lit 47],
  [nat_lit 19, nat_lit 9],
  [nat_lit 29, nat_lit 9],
  [nat_lit 29, nat_lit 19],
  [nat_lit 39, nat_lit 9],
  [nat_lit 39, nat_lit 19],
  [nat_lit 39, nat_lit 29],
  [nat_lit 49, nat_lit 9],
  [nat_lit 49, nat_lit 19],
  [nat_lit 49, nat_lit 29],
  [nat_lit 49, nat_lit 39],
  [nat_lit 59, nat_lit 9],
  [nat_lit 59, nat_lit 19],
  [nat_lit 59, nat_lit 29],
  [nat_lit 59, nat_lit 39],
  [nat_lit 59, nat_lit 49],
  [nat_lit 21, nat_lit 11],
  [nat_lit 31, nat_lit 11],
  [nat_lit 31, nat_lit 21],
  [nat_lit 41, nat_lit 11],
  [nat_lit 41, nat_lit 21],
  [nat_lit 41, nat_lit 31],
  [nat_lit 51, nat_lit 11],
  [nat_lit 51, nat_lit 21],
  [nat_lit 51, nat_lit 31],
  [nat_lit 51, nat_lit 41],
  [nat_lit 61, nat_lit 11],
  [nat_lit 61, nat_lit 21],
  [nat_lit 61, nat_lit 31],
  [nat_lit 61, nat_lit 41],
  [nat_lit 61, nat_lit 51]]

set_option maxRecDepth 100000 in
/-- The certificate without its last step. -/
def steps : List Step := [.add (nat_lit 82) [nat_lit 55, nat_lit 57, nat_lit 59, nat_lit 61] [nat_lit 51, nat_lit 47, nat_lit 66, nat_lit 62, nat_lit 81, nat_lit 77, nat_lit 32, nat_lit 36, nat_lit 1, nat_lit 5, nat_lit 13],
  .add (nat_lit 83) [nat_lit 43, nat_lit 57, nat_lit 59, nat_lit 61] [nat_lit 50, nat_lit 47, nat_lit 65, nat_lit 62, nat_lit 80, nat_lit 77, nat_lit 13, nat_lit 16, nat_lit 1, nat_lit 4, nat_lit 25],
  .add (nat_lit 84) [nat_lit 57, nat_lit 59, nat_lit 61] [nat_lit 66, nat_lit 65, nat_lit 62, nat_lit 81, nat_lit 80, nat_lit 77, nat_lit 47, nat_lit 50, nat_lit 51, nat_lit 83, nat_lit 5, nat_lit 28, nat_lit 31, nat_lit 1, nat_lit 4, nat_lit 10],
  .del [nat_lit 83, nat_lit 82],
  .add (nat_lit 85) [nat_lit 3, nat_lit 45, nat_lit 59, nat_lit 61] [nat_lit 31, nat_lit 29, nat_lit 65, nat_lit 63, nat_lit 80, nat_lit 78, nat_lit 7, nat_lit 10, nat_lit 2, nat_lit 4, nat_lit 41],
  .add (nat_lit 86) [nat_lit 45, nat_lit 59, nat_lit 61] [nat_lit 65, nat_lit 63, nat_lit 62, nat_lit 80, nat_lit 78, nat_lit 77, nat_lit 28, nat_lit 29, nat_lit 31, nat_lit 85, nat_lit 1, nat_lit 37, nat_lit 40, nat_lit 2, nat_lit 4, nat_lit 11],
  .del [nat_lit 85],
  .add (nat_lit 87) [nat_lit 7, nat_lit 43, nat_lit 59, nat_lit 61] [nat_lit 16, nat_lit 14, nat_lit 65, nat_lit 63, nat_lit 80, nat_lit 78, nat_lit 37, nat_lit 40, nat_lit 2, nat_lit 4, nat_lit 26],
  .add (nat_lit 88) [nat_lit 43, nat_lit 59, nat_lit 61] [nat_lit 65, nat_lit 63, nat_lit 62, nat_lit 80, nat_lit 78, nat_lit 77, nat_lit 13, nat_lit 14, nat_lit 16, nat_lit 87, nat_lit 1, nat_lit 22, nat_lit 25, nat_lit 2, nat_lit 4, nat_lit 41],
  .del [nat_lit 87],
  .add (nat_lit 89) [nat_lit 33, nat_lit 59, nat_lit 61] [nat_lit 86, nat_lit 66, nat_lit 81, nat_lit 88, nat_lit 5, nat_lit 45, nat_lit 43, nat_lit 64, nat_lit 62, nat_lit 79, nat_lit 77, nat_lit 10, nat_lit 12, nat_lit 1, nat_lit 3, nat_lit 23],
  .add (nat_lit 90) [nat_lit 59, nat_lit 61] [nat_lit 81, nat_lit 80, nat_lit 79, nat_lit 77, nat_lit 62, nat_lit 64, nat_lit 65, nat_lit 66, nat_lit 86, nat_lit 88, nat_lit 5, nat_lit 43, nat_lit 45, nat_lit 46, nat_lit 89, nat_lit 4, nat_lit 25, nat_lit 27, nat_lit 1, nat_lit 3, nat_lit 8],
  .del [nat_lit 89, nat_lit 88, nat_lit 86, nat_lit 84],
  .add (nat_lit 91) [nat_lit 27, nat_lit 3, nat_lit 35, nat_lit 61] [nat_lit 13, nat_lit 7, nat_lit 31, nat_lit 26, nat_lit 81, nat_lit 78, nat_lit 39, nat_lit 45, nat_lit 2, nat_lit 5, nat_lit 59],
  .add (nat_lit 92) [nat_lit 3, nat_lit 35, nat_lit 61] [nat_lit 31, nat_lit 27, nat_lit 26, nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 7, nat_lit 8, nat_lit 13, nat_lit 91, nat_lit 3, nat_lit 54, nat_lit 60, nat_lit 2, nat_lit 5, nat_lit 44],
  .del [nat_lit 91],
  .add (nat_lit 93) [nat_lit 23, nat_lit 48, nat_lit 18, nat_lit 44, nat_lit 14, nat_lit 61] [nat_lit 81, nat_lit 78, nat_lit 9, nat_lit 15, nat_lit 2, nat_lit 5, nat_lit 44],
  .add (nat_lit 94) [nat_lit 35, nat_lit 6, nat_lit 61] [nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 25, nat_lit 26, nat_lit 27, nat_lit 31, nat_lit 92, nat_lit 1, nat_lit 52, nat_lit 53, nat_lit 58, nat_lit 93, nat_lit 3, nat_lit 39, nat_lit 45, nat_lit 2, nat_lit 5, nat_lit 14],
  .add (nat_lit 95) [nat_lit 27, nat_lit 9, nat_lit 33, nat_lit 61] [nat_lit 58, nat_lit 52, nat_lit 16, nat_lit 11, nat_lit 81, nat_lit 78, nat_lit 39, nat_lit 45, nat_lit 2, nat_lit 5, nat_lit 29],
  .add (nat_lit 96) [nat_lit 9, nat_lit 33, nat_lit 61] [nat_lit 16, nat_lit 12, nat_lit 11, nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 52, nat_lit 53, nat_lit 58, nat_lit 95, nat_lit 3, nat_lit 24, nat_lit 30, nat_lit 2, nat_lit 5, nat_lit 44],
  .del [nat_lit 95],
  .add (nat_lit 97) [nat_lit 29, nat_lit 44, nat_lit 14, nat_lit 42, nat_lit 12, nat_lit 61] [nat_lit 81, nat_lit 78, nat_lit 54, nat_lit 60, nat_lit 2, nat_lit 5, nat_lit 44],
  .add (nat_lit 98) [nat_lit 33, nat_lit 6, nat_lit 61] [nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 10, nat_lit 11, nat_lit 12, nat_lit 16, nat_lit 96, nat_lit 1, nat_lit 22, nat_lit 23, nat_lit 28, nat_lit 97, nat_lit 3, nat_lit 39, nat_lit 45, nat_lit 2, nat_lit 5, nat_lit 59],
  .add (nat_lit 99) [nat_lit 13, nat_lit 49, nat_lit 26, nat_lit 6, nat_lit 61] [nat_lit 60, nat_lit 58, nat_lit 79, nat_lit 77, nat_lit 7, nat_lit 9, nat_lit 1, nat_lit 3, nat_lit 23],
  .add (nat_lit 100) [nat_lit 49, nat_lit 37, nat_lit 6, nat_lit 61] [nat_lit 42, nat_lit 41, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 58, nat_lit 59, nat_lit 60, nat_lit 99, nat_lit 2, nat_lit 22, nat_lit 24, nat_lit 1, nat_lit 3, nat_lit 8],
  .add (nat_lit 101) [nat_lit 15, nat_lit 43, nat_lit 26, nat_lit 6, nat_lit 61] [nat_lit 15, nat_lit 13, nat_lit 79, nat_lit 77, nat_lit 22, nat_lit 24, nat_lit 1, nat_lit 3, nat_lit 53],
  .add (nat_lit 102) [nat_lit 43, nat_lit 37, nat_lit 6, nat_lit 61] [nat_lit 42, nat_lit 41, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 13, nat_lit 14, nat_lit 15, nat_lit 101, nat_lit 2, nat_lit 52, nat_lit 54, nat_lit 1, nat_lit 3, nat_lit 23],
  .add (nat_lit 103) [nat_lit 19, nat_lit 37, nat_lit 6, nat_lit 61] [nat_lit 46, nat_lit 100, nat_lit 81, nat_lit 102, nat_lit 5, nat_lit 30, nat_lit 28, nat_lit 42, nat_lit 79, nat_lit 77, nat_lit 52, nat_lit 54, nat_lit 1, nat_lit 3, nat_lit 8],
  .add (nat_lit 104) [nat_lit 37, nat_lit 6, nat_lit 61] [nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 41, nat_lit 42, nat_lit 46, nat_lit 100, nat_lit 102, nat_lit 5, nat_lit 28, nat_lit 29, nat_lit 30, nat_lit 103, nat_lit 2, nat_lit 7, nat_lit 9, nat_lit 1, nat_lit 3, nat_lit 53],
  .del [nat_lit 103, nat_lit 102, nat_lit 100],
  .add (nat_lit 105) [nat_lit 23, nat_lit 6, nat_lit 61] [nat_lit 80, nat_lit 94, nat_lit 98, nat_lit 104, nat_lit 4, nat_lit 61, nat_lit 56, nat_lit 55, nat_lit 77, nat_lit 8, nat_lit 1, nat_lit 22, nat_lit 28, nat_lit 93],
  .add (nat_lit 106) [nat_lit 25, nat_lit 6, nat_lit 61] [nat_lit 80, nat_lit 94, nat_lit 98, nat_lit 104, nat_lit 4, nat_lit 61, nat_lit 56, nat_lit 55, nat_lit 81, nat_lit 78, nat_lit 77, nat_lit 23, nat_lit 24, nat_lit 30, nat_lit 1, nat_lit 7, nat_lit 13, nat_lit 2, nat_lit 5, nat_lit 44],
  .add (nat_lit 107) [nat_lit 3, nat_lit 6, nat_lit 61] [nat_lit 105, nat_lit 80, nat_lit 94, nat_lit 98, nat_lit 104, nat_lit 4, nat_lit 57, nat_lit 79, nat_lit 106, nat_lit 3, nat_lit 45, nat_lit 39, nat_lit 61, nat_lit 56, nat_lit 81, nat_lit 78, nat_lit 7, nat_lit 13, nat_lit 2, nat_lit 5, nat_lit 29],
  .add (nat_lit 108) [nat_lit 6, nat_lit 61] [nat_lit 81, nat_lit 80, nat_lit 79, nat_lit 78, nat_lit 77, nat_lit 94, nat_lit 98, nat_lit 104, nat_lit 4, nat_lit 55, nat_lit 56, nat_lit 57, nat_lit 61, nat_lit 105, nat_lit 106, nat_lit 3, nat_lit 39, nat_lit 45, nat_lit 107, nat_lit 1, nat_lit 22, nat_lit 28, nat_lit 2, nat_lit 5, nat_lit 14],
  .del [nat_lit 107, nat_lit 106, nat_lit 105, nat_lit 104, nat_lit 101, nat_lit 99, nat_lit 98, nat_lit 94],
  .add (nat_lit 109) [nat_lit 5, nat_lit 18, nat_lit 61] [nat_lit 108, nat_lit 43, nat_lit 38, nat_lit 37, nat_lit 81, nat_lit 79, nat_lit 78, nat_lit 22, nat_lit 23, nat_lit 28, nat_lit 2, nat_lit 9, nat_lit 14, nat_lit 3, nat_lit 5, nat_lit 60],
  .add (nat_lit 110) [nat_lit 13, nat_lit 49, nat_lit 61] [nat_lit 61, nat_lit 60, nat_lit 108, nat_lit 40, nat_lit 38, nat_lit 80, nat_lit 79, nat_lit 9, nat_lit 11, nat_lit 3, nat_lit 4, nat_lit 27],
  .add (nat_lit 111) [nat_lit 49, nat_lit 18, nat_lit 61] [nat_lit 108, nat_lit 40, nat_lit 38, nat_lit 37, nat_lit 80, nat_lit 79, nat_lit 78, nat_lit 60, nat_lit 61, nat_lit 110, nat_lit 2, nat_lit 24, nat_lit 26, nat_lit 3, nat_lit 4, nat_lit 12],
  .add (nat_lit 112) [nat_lit 15, nat_lit 48, nat_lit 61] [nat_lit 108, nat_lit 43, nat_lit 40, nat_lit 38, nat_lit 81, nat_lit 80, nat_lit 79, nat_lit 24, nat_lit 26, nat_lit 29, nat_lit 5, nat_lit 15, nat_lit 16, nat_lit 3, nat_lit 4, nat_lit 57],
  .add (nat_lit 113) [nat_lit 18, nat_lit 61] [nat_lit 108, nat_lit 43, nat_lit 40, nat_lit 38, nat_lit 37, nat_lit 81, nat_lit 80, nat_lit 79, nat_lit 78, nat_lit 111, nat_lit 112, nat_lit 2, nat_lit 9, nat_lit 11, nat_lit 14, nat_lit 5, nat_lit 30, nat_lit 31, nat_lit 3, nat_lit 4, nat_lit 57],
  .del [nat_lit 111, nat_lit 109, nat_lit 93],
  .add (nat_lit 114) [nat_lit 23, nat_lit 61] [nat_lit 113, nat_lit 59, nat_lit 56, nat_lit 108, nat_lit 43, nat_lit 40, nat_lit 81, nat_lit 80, nat_lit 12, nat_lit 15, nat_lit 4, nat_lit 5, nat_lit 31],
  .add (nat_lit 115) [nat_lit 61] [nat_lit 79, nat_lit 80, nat_lit 81, nat_lit 108, nat_lit 38, nat_lit 40, nat_lit 43, nat_lit 113, nat_lit 54, nat_lit 56, nat_lit 59, nat_lit 114, nat_lit 3, nat_lit 27, nat_lit 30, nat_lit 4, nat_lit 5, nat_lit 16],
  .add (nat_lit 116) [nat_lit 47, nat_lit 33, nat_lit 25] [nat_lit 115, nat_lit 20, nat_lit 11, nat_lit 10, nat_lit 34, nat_lit 24, nat_lit 23, nat_lit 43, nat_lit 44, nat_lit 51, nat_lit 6, nat_lit 62, nat_lit 63, nat_lit 1, nat_lit 2, nat_lit 67],
  .add (nat_lit 117) [nat_lit 17, nat_lit 10, nat_lit 52, nat_lit 2, nat_lit 25] [nat_lit 115, nat_lit 34, nat_lit 23, nat_lit 37, nat_lit 48, nat_lit 1, nat_lit 6, nat_lit 62],
  .add (nat_lit 118) [nat_lit 33, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 34, nat_lit 30, nat_lit 24, nat_lit 23, nat_lit 10, nat_lit 11, nat_lit 16, nat_lit 20, nat_lit 116, nat_lit 5, nat_lit 73, nat_lit 74, nat_lit 117, nat_lit 2, nat_lit 52, nat_lit 63, nat_lit 1, nat_lit 6, nat_lit 47],
  .add (nat_lit 119) [nat_lit 13, nat_lit 58, nat_lit 8, nat_lit 10, nat_lit 25] [nat_lit 115, nat_lit 34, nat_lit 23, nat_lit 7, nat_lit 18, nat_lit 1, nat_lit 6, nat_lit 47],
  .add (nat_lit 120) [nat_lit 51, nat_lit 36, nat_lit 32, nat_lit 25] [nat_lit 115, nat_lit 34, nat_lit 27, nat_lit 24, nat_lit 23, nat_lit 73, nat_lit 74, nat_lit 76, nat_lit 4, nat_lit 55, nat_lit 56, nat_lit 65, nat_lit 119, nat_lit 2, nat_lit 37, nat_lit 48, nat_lit 1, nat_lit 6, nat_lit 17],
  .add (nat_lit 121) [nat_lit 17, nat_lit 36, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 118, nat_lit 120, nat_lit 34, nat_lit 30, nat_lit 27, nat_lit 44, nat_lit 48, nat_lit 5, nat_lit 13, nat_lit 21, nat_lit 117, nat_lit 6, nat_lit 70, nat_lit 65, nat_lit 4],
  .add (nat_lit 122) [nat_lit 13, nat_lit 36, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 118, nat_lit 120, nat_lit 34, nat_lit 30, nat_lit 27, nat_lit 23, nat_lit 7, nat_lit 14, nat_lit 18, nat_lit 5, nat_lit 43, nat_lit 51, nat_lit 6, nat_lit 62, nat_lit 65, nat_lit 1, nat_lit 4, nat_lit 70],
  .add (nat_lit 123) [nat_lit 7, nat_lit 58, nat_lit 50, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 34, nat_lit 30, nat_lit 43, nat_lit 47, nat_lit 5, nat_lit 6, nat_lit 21],
  .add (nat_lit 124) [nat_lit 21, nat_lit 36, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 118, nat_lit 120, nat_lit 34, nat_lit 30, nat_lit 27, nat_lit 23, nat_lit 67, nat_lit 71, nat_lit 4, nat_lit 55, nat_lit 65, nat_lit 123, nat_lit 1, nat_lit 13, nat_lit 17, nat_lit 5, nat_lit 6, nat_lit 51],
  .add (nat_lit 125) [nat_lit 36, nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 118, nat_lit 34, nat_lit 30, nat_lit 27, nat_lit 24, nat_lit 23, nat_lit 120, nat_lit 121, nat_lit 122, nat_lit 124, nat_lit 2, nat_lit 52, nat_lit 56, nat_lit 63, nat_lit 4, nat_lit 123, nat_lit 70, nat_lit 1, nat_lit 13, nat_lit 17, nat_lit 5, nat_lit 6, nat_lit 51],
  .del [nat_lit 124, nat_lit 122, nat_lit 121],
  .add (nat_lit 126) [nat_lit 43, nat_lit 56, nat_lit 16, nat_lit 6, nat_lit 54, nat_lit 14, nat_lit 4] [nat_lit 115, nat_lit 13, nat_lit 14, nat_lit 21, nat_lit 6, nat_lit 62, nat_lit 63, nat_lit 1, nat_lit 2, nat_lit 67],
  .add (nat_lit 127) [nat_lit 9, nat_lit 20, nat_lit 56, nat_lit 16, nat_lit 54, nat_lit 14] [nat_lit 115, nat_lit 52, nat_lit 62, nat_lit 2, nat_lit 6, nat_lit 18],
  .add (nat_lit 128) [nat_lit 25, nat_lit 48] [nat_lit 115, nat_lit 23, nat_lit 24, nat_lit 30, nat_lit 34, nat_lit 125, nat_lit 40, nat_lit 41, nat_lit 46, nat_lit 50, nat_lit 126, nat_lit 5, nat_lit 73, nat_lit 74, nat_lit 127, nat_lit 1, nat_lit 7, nat_lit 17, nat_lit 2, nat_lit 6, nat_lit 63],
  .del [nat_lit 125, nat_lit 123, nat_lit 118],
  .add (nat_lit 129) [nat_lit 37, nat_lit 59, nat_lit 51, nat_lit 23] [nat_lit 63, nat_lit 62, nat_lit 74, nat_lit 73, nat_lit 9, nat_lit 8, nat_lit 40, nat_lit 41, nat_lit 1, nat_lit 2, nat_lit 22],
  .add (nat_lit 130) [nat_lit 59, nat_lit 51, nat_lit 23] [nat_lit 76, nat_lit 74, nat_lit 73, nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 62, nat_lit 63, nat_lit 65, nat_lit 129, nat_lit 4, nat_lit 25, nat_lit 26, nat_lit 1, nat_lit 2, nat_lit 37],
  .del [nat_lit 129],
  .add (nat_lit 131) [nat_lit 7, nat_lit 36, nat_lit 51, nat_lit 23] [nat_lit 115, nat_lit 130, nat_lit 76, nat_lit 74, nat_lit 19, nat_lit 12, nat_lit 9, nat_lit 37, nat_lit 47, nat_lit 6, nat_lit 33, nat_lit 35, nat_lit 2, nat_lit 4, nat_lit 56],
  .add (nat_lit 132) [nat_lit 9, nat_lit 36, nat_lit 51, nat_lit 23] [nat_lit 115, nat_lit 130, nat_lit 76, nat_lit 74, nat_lit 19, nat_lit 12, nat_lit 9, nat_lit 52, nat_lit 55, nat_lit 4, nat_lit 26, nat_lit 35, nat_lit 2, nat_lit 6, nat_lit 48],
  .add (nat_lit 133) [nat_lit 36, nat_lit 51, nat_lit 23] [nat_lit 115, nat_lit 130, nat_lit 76, nat_lit 74, nat_lit 73, nat_lit 19, nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 131, nat_lit 132, nat_lit 1, nat_lit 22, nat_lit 25, nat_lit 32, nat_lit 4, nat_lit 6, nat_lit 56, nat_lit 48, nat_lit 2],
  .del [nat_lit 132, nat_lit 131],
  .add (nat_lit 134) [nat_lit 51, nat_lit 23] [nat_lit 115, nat_lit 19, nat_lit 9, nat_lit 8, nat_lit 73, nat_lit 74, nat_lit 130, nat_lit 133, nat_lit 40, nat_lit 41, nat_lit 50, nat_lit 6, nat_lit 32, nat_lit 33, nat_lit 1, nat_lit 2, nat_lit 52],
  .del [nat_lit 133, nat_lit 130],
  .add (nat_lit 135) [nat_lit 37, nat_lit 58, nat_lit 23, nat_lit 48] [nat_lit 115, nat_lit 134, nat_lit 19, nat_lit 15, nat_lit 46, nat_lit 50, nat_lit 5, nat_lit 6, nat_lit 36],
  .add (nat_lit 136) [nat_lit 55, nat_lit 36, nat_lit 10, nat_lit 23, nat_lit 48] [nat_lit 134, nat_lit 15, nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 32, nat_lit 33, nat_lit 35, nat_lit 36, nat_lit 5, nat_lit 43, nat_lit 44, nat_lit 1, nat_lit 52, nat_lit 55, nat_lit 2, nat_lit 4, nat_lit 71],
  .add (nat_lit 137) [nat_lit 58, nat_lit 10, nat_lit 23, nat_lit 48] [nat_lit 115, nat_lit 134, nat_lit 19, nat_lit 15, nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 135, nat_lit 136, nat_lit 6, nat_lit 47, nat_lit 48, nat_lit 51, nat_lit 5, nat_lit 28, nat_lit 29, nat_lit 31, nat_lit 1, nat_lit 52, nat_lit 55, nat_lit 2, nat_lit 4, nat_lit 71],
  .add (nat_lit 138) [nat_lit 57, nat_lit 10, nat_lit 23, nat_lit 48] [nat_lit 137, nat_lit 62, nat_lit 134, nat_lit 15, nat_lit 8, nat_lit 47, nat_lit 51, nat_lit 1, nat_lit 5, nat_lit 28],
  .add (nat_lit 139) [nat_lit 45, nat_lit 36, nat_lit 38, nat_lit 18, nat_lit 8, nat_lit 10, nat_lit 23] [nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 28, nat_lit 29, nat_lit 31, nat_lit 1, nat_lit 4, nat_lit 37, nat_lit 71, nat_lit 2],
  .add (nat_lit 140) [nat_lit 36, nat_lit 10, nat_lit 23, nat_lit 48] [nat_lit 137, nat_lit 65, nat_lit 63, nat_lit 62, nat_lit 134, nat_lit 15, nat_lit 12, nat_lit 9, nat_lit 8, nat_lit 139, nat_lit 5, nat_lit 43, nat_lit 44, nat_lit 1, nat_lit 22, nat_lit 25, nat_lit 2, nat_lit 4, nat_lit 71],
  .del [nat_lit 136],
  .add (nat_lit 141) [nat_lit 10, nat_lit 23, nat_lit 48] [nat_lit 134, nat_lit 15, nat_lit 8, nat_lit 137, nat_lit 62, nat_lit 140, nat_lit 40, nat_lit 46, nat_lit 1, nat_lit 5, nat_lit 28],
  .del [nat_lit 140, nat_lit 138, nat_lit 137],
  .add (nat_lit 142) [nat_lit 37, nat_lit 14, nat_lit 23, nat_lit 48] [nat_lit 141, nat_lit 67, nat_lit 9, nat_lit 41, nat_lit 135, nat_lit 2, nat_lit 63],
  .add (nat_lit 143) [nat_lit 45, nat_lit 23, nat_lit 48] [nat_lit 115, nat_lit 141, nat_lit 70, nat_lit 67, nat_lit 19, nat_lit 12, nat_lit 9, nat_lit 29, nat_lit 31, nat_lit 36, nat_lit 142, nat_lit 4, nat_lit 56, nat_lit 65, nat_lit 2, nat_lit 6, nat_lit 48],
  .add (nat_lit 144) [nat_lit 55, nat_lit 36, nat_lit 16, nat_lit 40, nat_lit 20, nat_lit 32, nat_lit 12] [nat_lit 33, nat_lit 35, nat_lit 2, nat_lit 4, nat_lit 56],
  .add (nat_lit 145) [nat_lit 23, nat_lit 48] [nat_lit 115, nat_lit 9, nat_lit 12, nat_lit 15, nat_lit 19, nat_lit 134, nat_lit 141, nat_lit 67, nat_lit 70, nat_lit 143, nat_lit 5, nat_lit 44, nat_lit 46, nat_lit 51, nat_lit 144, nat_lit 6, nat_lit 63, nat_lit 65, nat_lit 2, nat_lit 4, nat_lit 26],
  .del [nat_lit 143, nat_lit 142, nat_lit 141, nat_lit 135],
  .add (nat_lit 146) [nat_lit 53, nat_lit 41, nat_lit 15, nat_lit 8, nat_lit 48] [nat_lit 76, nat_lit 70, nat_lit 29, nat_lit 22, nat_lit 17, nat_lit 21, nat_lit 1, nat_lit 5, nat_lit 43],
  .add (nat_lit 147) [nat_lit 41, nat_lit 15, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 33, nat_lit 29, nat_lit 22, nat_lit 64, nat_lit 53, nat_lit 70, nat_lit 76, nat_lit 146, nat_lit 6, nat_lit 47, nat_lit 51, nat_lit 1, nat_lit 5, nat_lit 13],
  .add (nat_lit 148) [nat_lit 15, nat_lit 36, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 64, nat_lit 57, nat_lit 53, nat_lit 22, nat_lit 26, nat_lit 29, nat_lit 33, nat_lit 147, nat_lit 4, nat_lit 10, nat_lit 16, nat_lit 20, nat_lit 6, nat_lit 47, nat_lit 51, nat_lit 1, nat_lit 5, nat_lit 73],
  .add (nat_lit 149) [nat_lit 57, nat_lit 50, nat_lit 10, nat_lit 42, nat_lit 2, nat_lit 8, nat_lit 48] [nat_lit 47, nat_lit 51, nat_lit 1, nat_lit 5, nat_lit 28],
  .add (nat_lit 150) [nat_lit 33, nat_lit 16, nat_lit 14, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 64, nat_lit 54, nat_lit 53, nat_lit 10, nat_lit 11, nat_lit 16, nat_lit 20, nat_lit 2, nat_lit 67, nat_lit 74, nat_lit 149, nat_lit 6, nat_lit 32, nat_lit 36, nat_lit 1, nat_lit 5, nat_lit 43],
  .add (nat_lit 151) [nat_lit 5, nat_lit 56, nat_lit 32, nat_lit 16, nat_lit 14, nat_lit 36, nat_lit 29] [nat_lit 115, nat_lit 64, nat_lit 57, nat_lit 54, nat_lit 25, nat_lit 32, nat_lit 4, nat_lit 6, nat_lit 71, nat_lit 18, nat_lit 2],
  .add (nat_lit 152) [nat_lit 13, nat_lit 46, nat_lit 56, nat_lit 32, nat_lit 36, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 64, nat_lit 57, nat_lit 14, nat_lit 18, nat_lit 6, nat_lit 35, nat_lit 36, nat_lit 4, nat_lit 5, nat_lit 76],
  .add (nat_lit 153) [nat_lit 46, nat_lit 56, nat_lit 16, nat_lit 36, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 148, nat_lit 150, nat_lit 64, nat_lit 57, nat_lit 54, nat_lit 152, nat_lit 2, nat_lit 71, nat_lit 74, nat_lit 4, nat_lit 31, nat_lit 35, nat_lit 5, nat_lit 6, nat_lit 21],
  .add (nat_lit 154) [nat_lit 3, nat_lit 56, nat_lit 32, nat_lit 16, nat_lit 14, nat_lit 36, nat_lit 29] [nat_lit 115, nat_lit 64, nat_lit 57, nat_lit 54, nat_lit 7, nat_lit 17, nat_lit 2, nat_lit 6, nat_lit 71, nat_lit 35, nat_lit 4],
  .add (nat_lit 155) [nat_lit 56, nat_lit 16, nat_lit 36, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 148, nat_lit 150, nat_lit 64, nat_lit 57, nat_lit 54, nat_lit 53, nat_lit 151, nat_lit 153, nat_lit 43, nat_lit 154, nat_lit 1, nat_lit 67, nat_lit 70, nat_lit 2, nat_lit 4, nat_lit 18, nat_lit 35, nat_lit 6],
  .del [nat_lit 153],
  .add (nat_lit 156) [nat_lit 35, nat_lit 13, nat_lit 8, nat_lit 57, nat_lit 48] [nat_lit 14, nat_lit 7, nat_lit 51, nat_lit 47, nat_lit 25, nat_lit 31, nat_lit 1, nat_lit 5, nat_lit 73],
  .add (nat_lit 157) [nat_lit 13, nat_lit 29, nat_lit 57, nat_lit 32, nat_lit 48] [nat_lit 57, nat_lit 53, nat_lit 50, nat_lit 7, nat_lit 14, nat_lit 156, nat_lit 4, nat_lit 70, nat_lit 76, nat_lit 149],
  .add (nat_lit 158) [nat_lit 29, nat_lit 57, nat_lit 32, nat_lit 48] [nat_lit 51, nat_lit 50, nat_lit 48, nat_lit 47, nat_lit 53, nat_lit 54, nat_lit 57, nat_lit 148, nat_lit 157, nat_lit 2, nat_lit 67, nat_lit 71, nat_lit 74, nat_lit 4, nat_lit 25, nat_lit 31, nat_lit 1, nat_lit 5, nat_lit 13],
  .del [nat_lit 157],
  .add (nat_lit 159) [nat_lit 13, nat_lit 31, nat_lit 57, nat_lit 48] [nat_lit 75, nat_lit 72, nat_lit 68, nat_lit 51, nat_lit 50, nat_lit 7, nat_lit 11, nat_lit 14, nat_lit 149, nat_lit 5, nat_lit 55, nat_lit 31, nat_lit 4],
  .add (nat_lit 160) [nat_lit 33, nat_lit 8, nat_lit 31, nat_lit 57, nat_lit 48] [nat_lit 75, nat_lit 68, nat_lit 10, nat_lit 16, nat_lit 149],
  .add (nat_lit 161) [nat_lit 19, nat_lit 31, nat_lit 57, nat_lit 48] [nat_lit 75, nat_lit 72, nat_lit 68, nat_lit 51, nat_lit 50, nat_lit 47, nat_lit 52, nat_lit 56, nat_lit 160, nat_lit 4, nat_lit 25, nat_lit 31, nat_lit 1, nat_lit 5, nat_lit 13],
  .add (nat_lit 162) [nat_lit 31, nat_lit 57, nat_lit 48] [nat_lit 51, nat_lit 50, nat_lit 48, nat_lit 47, nat_lit 68, nat_lit 69, nat_lit 72, nat_lit 75, nat_lit 159, nat_lit 161, nat_lit 2, nat_lit 22, nat_lit 26, nat_lit 29, nat_lit 5, nat_lit 13, nat_lit 16, nat_lit 1, nat_lit 4, nat_lit 55],
  .del [nat_lit 161, nat_lit 160, nat_lit 159],
  .add (nat_lit 163) [nat_lit 57, nat_lit 48] [nat_lit 145, nat_lit 128, nat_lit 48, nat_lit 49, nat_lit 50, nat_lit 162, nat_lit 3, nat_lit 148, nat_lit 158, nat_lit 150],
  .del [nat_lit 162, nat_lit 158, nat_lit 156, nat_lit 149],
  .add (nat_lit 164) [nat_lit 33, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 64, nat_lit 53, nat_lit 163, nat_lit 10, nat_lit 16, nat_lit 20, nat_lit 6, nat_lit 32, nat_lit 33, nat_lit 36, nat_lit 150, nat_lit 37, nat_lit 44, nat_lit 1, nat_lit 5, nat_lit 73],
  .del [nat_lit 150],
  .add (nat_lit 165) [nat_lit 11, nat_lit 17, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 44, nat_lit 41, nat_lit 164, nat_lit 64, nat_lit 57, nat_lit 163, nat_lit 70, nat_lit 73, nat_lit 4, nat_lit 31, nat_lit 35, nat_lit 5, nat_lit 6, nat_lit 21],
  .add (nat_lit 166) [nat_lit 43, nat_lit 10, nat_lit 6, nat_lit 29, nat_lit 56] [nat_lit 115, nat_lit 64, nat_lit 53, nat_lit 13, nat_lit 21, nat_lit 1, nat_lit 6, nat_lit 32],
  .add (nat_lit 167) [nat_lit 45, nat_lit 10, nat_lit 6, nat_lit 29, nat_lit 56] [nat_lit 115, nat_lit 64, nat_lit 53, nat_lit 28, nat_lit 36, nat_lit 1, nat_lit 6, nat_lit 17],
  .add (nat_lit 168) [nat_lit 17, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 164, nat_lit 64, nat_lit 57, nat_lit 53, nat_lit 163, nat_lit 37, nat_lit 41, nat_lit 44, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 5, nat_lit 76, nat_lit 4, nat_lit 25, nat_lit 35, nat_lit 1, nat_lit 6, nat_lit 17],
  .del [nat_lit 165],
  .add (nat_lit 169) [nat_lit 10, nat_lit 14, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 163, nat_lit 168, nat_lit 155, nat_lit 46, nat_lit 40, nat_lit 64, nat_lit 54, nat_lit 53, nat_lit 166, nat_lit 167, nat_lit 5, nat_lit 74, nat_lit 2, nat_lit 7, nat_lit 18, nat_lit 1, nat_lit 6, nat_lit 32],
  .add (nat_lit 170) [nat_lit 14, nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 163, nat_lit 168, nat_lit 155, nat_lit 46, nat_lit 64, nat_lit 54, nat_lit 169, nat_lit 67, nat_lit 73, nat_lit 2, nat_lit 14, nat_lit 18, nat_lit 5, nat_lit 6, nat_lit 36],
  .del [nat_lit 169],
  .add (nat_lit 171) [nat_lit 29, nat_lit 48] [nat_lit 115, nat_lit 163, nat_lit 53, nat_lit 64, nat_lit 168, nat_lit 155, nat_lit 40, nat_lit 46, nat_lit 170, nat_lit 22, nat_lit 29, nat_lit 33, nat_lit 6, nat_lit 17, nat_lit 21, nat_lit 1, nat_lit 5, nat_lit 73],
  .del [nat_lit 170, nat_lit 168, nat_lit 164, nat_lit 155, nat_lit 152],
  .add (nat_lit 172) [nat_lit 53, nat_lit 45, nat_lit 36, nat_lit 40, nat_lit 20, nat_lit 16] [nat_lit 31, nat_lit 29, nat_lit 18, nat_lit 20, nat_lit 2, nat_lit 4, nat_lit 56],
  .add (nat_lit 173) [nat_lit 45, nat_lit 36, nat_lit 40, nat_lit 20, nat_lit 16, nat_lit 56] [nat_lit 115, nat_lit 29, nat_lit 31, nat_lit 36, nat_lit 172, nat_lit 6, nat_lit 63, nat_lit 65, nat_lit 2, nat_lit 4, nat_lit 11],
  .add (nat_lit 174) [nat_lit 11, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 171, nat_lit 163, nat_lit 145, nat_lit 128, nat_lit 67, nat_lit 68, nat_lit 70, nat_lit 73, nat_lit 3, nat_lit 42, nat_lit 45, nat_lit 173, nat_lit 5, nat_lit 14, nat_lit 16, nat_lit 21, nat_lit 144, nat_lit 6, nat_lit 63, nat_lit 65, nat_lit 2, nat_lit 4, nat_lit 26],
  .add (nat_lit 175) [nat_lit 15, nat_lit 59, nat_lit 43, nat_lit 10, nat_lit 48] [nat_lit 65, nat_lit 62, nat_lit 16, nat_lit 13, nat_lit 171, nat_lit 145, nat_lit 128, nat_lit 22, nat_lit 26, nat_lit 1, nat_lit 38, nat_lit 40, nat_lit 3, nat_lit 4, nat_lit 72],
  .add (nat_lit 176) [nat_lit 59, nat_lit 43, nat_lit 16, nat_lit 48] [nat_lit 16, nat_lit 14, nat_lit 13, nat_lit 174, nat_lit 171, nat_lit 145, nat_lit 128, nat_lit 62, nat_lit 63, nat_lit 65, nat_lit 175, nat_lit 2, nat_lit 69, nat_lit 71, nat_lit 3, nat_lit 38, nat_lit 42, nat_lit 1, nat_lit 4, nat_lit 25],
  .add (nat_lit 177) [nat_lit 41, nat_lit 43, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 21, nat_lit 163, nat_lit 176, nat_lit 6, nat_lit 33, nat_lit 32, nat_lit 14, nat_lit 13, nat_lit 174, nat_lit 171, nat_lit 145, nat_lit 128, nat_lit 71, nat_lit 72, nat_lit 2, nat_lit 3, nat_lit 52, nat_lit 38, nat_lit 1],
  .add (nat_lit 178) [nat_lit 36, nat_lit 43, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 177, nat_lit 21, nat_lit 163, nat_lit 176, nat_lit 6, nat_lit 35, nat_lit 32, nat_lit 16, nat_lit 14, nat_lit 13, nat_lit 174, nat_lit 171, nat_lit 145, nat_lit 128, nat_lit 144, nat_lit 4, nat_lit 69, nat_lit 55, nat_lit 3, nat_lit 1, nat_lit 38],
  .add (nat_lit 179) [nat_lit 43, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 174, nat_lit 171, nat_lit 163, nat_lit 145, nat_lit 128, nat_lit 13, nat_lit 14, nat_lit 21, nat_lit 176, nat_lit 6, nat_lit 32, nat_lit 33, nat_lit 178, nat_lit 40, nat_lit 42, nat_lit 1, nat_lit 3, nat_lit 52, nat_lit 69, nat_lit 2],
  .del [nat_lit 178, nat_lit 177, nat_lit 176],
  .add (nat_lit 180) [nat_lit 37, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 179, nat_lit 174, nat_lit 171, nat_lit 163, nat_lit 145, nat_lit 128, nat_lit 40, nat_lit 42, nat_lit 46, nat_lit 3, nat_lit 69, nat_lit 75, nat_lit 5, nat_lit 28, nat_lit 29, nat_lit 36, nat_lit 127, nat_lit 1, nat_lit 7, nat_lit 17, nat_lit 2, nat_lit 6, nat_lit 63],
  .add (nat_lit 181) [nat_lit 3, nat_lit 31, nat_lit 36, nat_lit 16, nat_lit 56] [nat_lit 115, nat_lit 72, nat_lit 69, nat_lit 7, nat_lit 10, nat_lit 17, nat_lit 144, nat_lit 6, nat_lit 63, nat_lit 65, nat_lit 2, nat_lit 4, nat_lit 26],
  .add (nat_lit 182) [nat_lit 15, nat_lit 54, nat_lit 2, nat_lit 6, nat_lit 40, nat_lit 36, nat_lit 10, nat_lit 56] [nat_lit 115, nat_lit 22, nat_lit 26, nat_lit 1, nat_lit 55, nat_lit 62, nat_lit 4, nat_lit 6, nat_lit 20],
  .add (nat_lit 183) [nat_lit 54, nat_lit 12, nat_lit 2, nat_lit 6, nat_lit 40, nat_lit 20, nat_lit 36, nat_lit 10, nat_lit 16, nat_lit 56] [nat_lit 115, nat_lit 182, nat_lit 127, nat_lit 2, nat_lit 1, nat_lit 56, nat_lit 63, nat_lit 25, nat_lit 4, nat_lit 6, nat_lit 20],
  .add (nat_lit 184) [nat_lit 12, nat_lit 2, nat_lit 56, nat_lit 6, nat_lit 40, nat_lit 20, nat_lit 36, nat_lit 10, nat_lit 16] [nat_lit 183, nat_lit 32, nat_lit 33, nat_lit 1, nat_lit 2, nat_lit 52],
  .del [nat_lit 183],
  .add (nat_lit 185) [nat_lit 55, nat_lit 32, nat_lit 2, nat_lit 6, nat_lit 40, nat_lit 36, nat_lit 10] [nat_lit 32, nat_lit 35, nat_lit 1, nat_lit 4, nat_lit 55],
  .add (nat_lit 186) [nat_lit 2, nat_lit 6, nat_lit 56, nat_lit 16, nat_lit 40, nat_lit 20, nat_lit 36, nat_lit 10] [nat_lit 115, nat_lit 184, nat_lit 11, nat_lit 18, nat_lit 185, nat_lit 182, nat_lit 6, nat_lit 127, nat_lit 65, nat_lit 1, nat_lit 4, nat_lit 25],
  .del [nat_lit 184],
  .add (nat_lit 187) [nat_lit 31, nat_lit 16, nat_lit 48] [nat_lit 180, nat_lit 179, nat_lit 174, nat_lit 163, nat_lit 69, nat_lit 72, nat_lit 75, nat_lit 173, nat_lit 5, nat_lit 43, nat_lit 181, nat_lit 186],
  .add (nat_lit 188) [nat_lit 40, nat_lit 2, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 187, nat_lit 3, nat_lit 45, nat_lit 38, nat_lit 180, nat_lit 179, nat_lit 174, nat_lit 163, nat_lit 186, nat_lit 74, nat_lit 5, nat_lit 28, nat_lit 31, nat_lit 36, nat_lit 1, nat_lit 55, nat_lit 62, nat_lit 4, nat_lit 6, nat_lit 20],
  .add (nat_lit 189) [nat_lit 2, nat_lit 16, nat_lit 48] [nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 187, nat_lit 3, nat_lit 45, nat_lit 38, nat_lit 179, nat_lit 174, nat_lit 163, nat_lit 188, nat_lit 71, nat_lit 76, nat_lit 5, nat_lit 28, nat_lit 29, nat_lit 36, nat_lit 1, nat_lit 127],
  .del [nat_lit 188],
  .add (nat_lit 190) [nat_lit 41, nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 189, nat_lit 17, nat_lit 7, nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 187, nat_lit 3, nat_lit 45, nat_lit 179, nat_lit 163, nat_lit 71, nat_lit 76, nat_lit 5, nat_lit 29, nat_lit 36, nat_lit 2, nat_lit 6, nat_lit 63],
  .add (nat_lit 191) [nat_lit 20, nat_lit 40, nat_lit 52, nat_lit 32, nat_lit 12, nat_lit 36, nat_lit 16, nat_lit 56] [nat_lit 115, nat_lit 144, nat_lit 6, nat_lit 63, nat_lit 65, nat_lit 2, nat_lit 4, nat_lit 26],
  .add (nat_lit 192) [nat_lit 16, nat_lit 48] [nat_lit 115, nat_lit 171, nat_lit 163, nat_lit 145, nat_lit 128, nat_lit 179, nat_lit 180, nat_lit 187, nat_lit 3, nat_lit 45, nat_lit 189, nat_lit 7, nat_lit 10, nat_lit 17, nat_lit 190, nat_lit 191, nat_lit 74, nat_lit 5, nat_lit 31, nat_lit 36, nat_lit 4, nat_lit 6, nat_lit 65],
  .del [nat_lit 190, nat_lit 189, nat_lit 187, nat_lit 180, nat_lit 179, nat_lit 174],
  .add (nat_lit 193) [nat_lit 3, nat_lit 38, nat_lit 48] [nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 192, nat_lit 39, nat_lit 3, nat_lit 75, nat_lit 72, nat_lit 44, nat_lit 41, nat_lit 10, nat_lit 13, nat_lit 4, nat_lit 5, nat_lit 31],
  .add (nat_lit 194) [nat_lit 59, nat_lit 48] [nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 192, nat_lit 39, nat_lit 3, nat_lit 75, nat_lit 72, nat_lit 68, nat_lit 44, nat_lit 41, nat_lit 37, nat_lit 62, nat_lit 65, nat_lit 193, nat_lit 1, nat_lit 25, nat_lit 28, nat_lit 4, nat_lit 5, nat_lit 16],
  .del [nat_lit 175],
  .add (nat_lit 195) [nat_lit 53, nat_lit 48] [nat_lit 145, nat_lit 128, nat_lit 171, nat_lit 192, nat_lit 39, nat_lit 3, nat_lit 75, nat_lit 72, nat_lit 68, nat_lit 44, nat_lit 41, nat_lit 37, nat_lit 17, nat_lit 20, nat_lit 21, nat_lit 5, nat_lit 28, nat_lit 31, nat_lit 1, nat_lit 4, nat_lit 55],
  .add (nat_lit 196) [nat_lit 48] [nat_lit 115, nat_lit 128, nat_lit 145, nat_lit 163, nat_lit 171, nat_lit 192, nat_lit 37, nat_lit 39, nat_lit 41, nat_lit 44, nat_lit 3, nat_lit 68, nat_lit 72, nat_lit 75, nat_lit 194, nat_lit 195, nat_lit 6, nat_lit 36, nat_lit 5, nat_lit 13, nat_lit 16, nat_lit 185],
  .add (nat_lit 197) [nat_lit 9] [nat_lit 196, nat_lit 58],
  .add (nat_lit 198) [nat_lit 19] [nat_lit 196, nat_lit 59],
  .add (nat_lit 199) [nat_lit 29] [nat_lit 196, nat_lit 60],
  .add (nat_lit 200) [nat_lit 39] [nat_lit 196, nat_lit 61],
  .add (nat_lit 201) [nat_lit 59] [nat_lit 196, nat_lit 66],
  .add (nat_lit 202) [nat_lit 43, nat_lit 35, nat_lit 2] [nat_lit 115, nat_lit 201, nat_lit 197, nat_lit 199, nat_lit 35, nat_lit 27, nat_lit 25, nat_lit 15, nat_lit 21, nat_lit 6, nat_lit 47, nat_lit 49, nat_lit 1, nat_lit 3, nat_lit 68],
  .add (nat_lit 203) [nat_lit 57, nat_lit 11, nat_lit 35] [nat_lit 198, nat_lit 199, nat_lit 68, nat_lit 67, nat_lit 27, nat_lit 26, nat_lit 48, nat_lit 49, nat_lit 2, nat_lit 3, nat_lit 9],
  .add (nat_lit 204) [nat_lit 11, nat_lit 35] [nat_lit 115, nat_lit 201, nat_lit 198, nat_lit 199, nat_lit 35, nat_lit 27, nat_lit 26, nat_lit 67, nat_lit 68, nat_lit 203, nat_lit 6, nat_lit 18, nat_lit 19, nat_lit 2, nat_lit 3, nat_lit 39],
  .del [nat_lit 203],
  .add (nat_lit 205) [nat_lit 35, nat_lit 2] [nat_lit 197, nat_lit 115, nat_lit 201, nat_lit 198, nat_lit 199, nat_lit 25, nat_lit 26, nat_lit 27, nat_lit 35, nat_lit 204, nat_lit 1, nat_lit 37, nat_lit 38, nat_lit 47, nat_lit 6, nat_lit 18, nat_lit 19, nat_lit 2, nat_lit 3, nat_lit 69],
  .del [nat_lit 202],
  .add (nat_lit 206) [nat_lit 55, nat_lit 10, nat_lit 33, nat_lit 2] [nat_lit 197, nat_lit 198, nat_lit 199, nat_lit 12, nat_lit 11, nat_lit 32, nat_lit 33, nat_lit 34, nat_lit 1, nat_lit 37, nat_lit 38, nat_lit 2, nat_lit 3, nat_lit 69],
  .add (nat_lit 207) [nat_lit 10, nat_lit 33, nat_lit 2] [nat_lit 115, nat_lit 201, nat_lit 197, nat_lit 198, nat_lit 199, nat_lit 20, nat_lit 12, nat_lit 11, nat_lit 206, nat_lit 6, nat_lit 47, nat_lit 48, nat_lit 49, nat_lit 1, nat_lit 22, nat_lit 23, nat_lit 2, nat_lit 3, nat_lit 69],
  .del [nat_lit 206],
  .add (nat_lit 208) [nat_lit 57, nat_lit 30, nat_lit 20, nat_lit 22, nat_lit 12] [nat_lit 198, nat_lit 199, nat_lit 48, nat_lit 49, nat_lit 2, nat_lit 3, nat_lit 24],
  .add (nat_lit 209) [nat_lit 33, nat_lit 2] [nat_lit 115, nat_lit 201, nat_lit 198, nat_lit 199, nat_lit 11, nat_lit 12, nat_lit 20, nat_lit 207, nat_lit 67, nat_lit 68, nat_lit 208, nat_lit 6, nat_lit 33, nat_lit 34, nat_lit 2, nat_lit 3, nat_lit 39],
  .del [nat_lit 207],
  .add (nat_lit 210) [nat_lit 25, nat_lit 20, nat_lit 37] [nat_lit 198, nat_lit 115, nat_lit 201, nat_lit 50, nat_lit 41, nat_lit 24, nat_lit 34, nat_lit 2, nat_lit 6, nat_lit 18],
  .add (nat_lit 211) [nat_lit 11, nat_lit 37] [nat_lit 199, nat_lit 198, nat_lit 115, nat_lit 201, nat_lit 50, nat_lit 42, nat_lit 41, nat_lit 67, nat_lit 68, nat_lit 210, nat_lit 3, nat_lit 9, nat_lit 19, nat_lit 2, nat_lit 6, nat_lit 33],
  .add (nat_lit 212) [nat_lit 2, nat_lit 40] [nat_lit 200, nat_lit 197, nat_lit 115, nat_lit 201, nat_lit 198, nat_lit 199, nat_lit 205, nat_lit 209, nat_lit 4, nat_lit 40, nat_lit 41, nat_lit 42, nat_lit 50, nat_lit 211, nat_lit 1, nat_lit 22, nat_lit 23, nat_lit 32, nat_lit 6, nat_lit 18, nat_lit 19, nat_lit 2, nat_lit 3, nat_lit 69],
  .del [nat_lit 185],
  .add (nat_lit 213) [nat_lit 55, nat_lit 40] [nat_lit 200, nat_lit 198, nat_lit 199, nat_lit 212, nat_lit 10, nat_lit 8, nat_lit 7, nat_lit 33, nat_lit 34, nat_lit 35, nat_lit 4, nat_lit 41, nat_lit 42, nat_lit 2, nat_lit 3, nat_lit 69],
  .add (nat_lit 214) [nat_lit 40] [nat_lit 115, nat_lit 201, nat_lit 200, nat_lit 198, nat_lit 199, nat_lit 212, nat_lit 7, nat_lit 8, nat_lit 10, nat_lit 17, nat_lit 213, nat_lit 6, nat_lit 48, nat_lit 49, nat_lit 50, nat_lit 4, nat_lit 26, nat_lit 27, nat_lit 2, nat_lit 3, nat_lit 69],
  .add (nat_lit 215) [nat_lit 11] [nat_lit 214, nat_lit 70],
  .add (nat_lit 216) [nat_lit 21] [nat_lit 214, nat_lit 71],
  .add (nat_lit 217) [nat_lit 31] [nat_lit 214, nat_lit 72],
  .add (nat_lit 218) [nat_lit 51] [nat_lit 214, nat_lit 76],
  .add (nat_lit 219) [nat_lit 22, nat_lit 57] [nat_lit 216, nat_lit 217, nat_lit 199, nat_lit 215, nat_lit 201, nat_lit 197, nat_lit 49, nat_lit 208, nat_lit 3, nat_lit 119],
  .del [nat_lit 208],
  .add (nat_lit 220) [nat_lit 57] [nat_lit 215, nat_lit 197, nat_lit 216, nat_lit 198, nat_lit 47, nat_lit 48, nat_lit 219, nat_lit 8, nat_lit 9, nat_lit 1, nat_lit 2, nat_lit 22],
  .add (nat_lit 221) [nat_lit 23] [nat_lit 115, nat_lit 201, nat_lit 220, nat_lit 215, nat_lit 197, nat_lit 216, nat_lit 198, nat_lit 8, nat_lit 9, nat_lit 19, nat_lit 6, nat_lit 32, nat_lit 33, nat_lit 1, nat_lit 2, nat_lit 37],
  .add (nat_lit 222) [nat_lit 25] [nat_lit 216, nat_lit 198, nat_lit 115, nat_lit 201, nat_lit 220, nat_lit 215, nat_lit 197, nat_lit 23, nat_lit 24, nat_lit 34, nat_lit 119, nat_lit 2, nat_lit 6, nat_lit 37, nat_lit 17, nat_lit 1],
  .add (nat_lit 223) [nat_lit 26] [nat_lit 222, nat_lit 199, nat_lit 217, nat_lit 221, nat_lit 3],
  .add (nat_lit 224) [nat_lit 7] [nat_lit 223, nat_lit 38],
  .add (nat_lit 225) [nat_lit 17] [nat_lit 223, nat_lit 39],
  .add (nat_lit 226) [nat_lit 37] [nat_lit 223, nat_lit 42],
  .add (nat_lit 227) [nat_lit 47] [nat_lit 223, nat_lit 45],
  .add (nat_lit 228) [nat_lit 15] [nat_lit 215, nat_lit 224, nat_lit 197, nat_lit 115, nat_lit 201, nat_lit 220, nat_lit 22, nat_lit 33, nat_lit 1, nat_lit 6, nat_lit 17],
  .add (nat_lit 229) [nat_lit 12] [nat_lit 228, nat_lit 198, nat_lit 216, nat_lit 225, nat_lit 2],
  .add (nat_lit 230) [nat_lit 3] [nat_lit 229, nat_lit 7],
  .add (nat_lit 231) [nat_lit 43] [nat_lit 229, nat_lit 14],
  .add (nat_lit 232) [nat_lit 53] [nat_lit 229, nat_lit 18],
  .add (nat_lit 233) [nat_lit 35] [nat_lit 230, nat_lit 205],
  .add (nat_lit 234) [nat_lit 4] [nat_lit 230, nat_lit 197, nat_lit 224, nat_lit 215, nat_lit 1],
  .add (nat_lit 235) [nat_lit 54] [nat_lit 232, nat_lit 220, nat_lit 201, nat_lit 115, nat_lit 6],
  .add (nat_lit 236) [nat_lit 45] [nat_lit 234, nat_lit 28]]

def lastStep : List Step := [.add (nat_lit 237) [] [nat_lit 235, nat_lit 234, nat_lit 32]]

/-- The last step without its last hint: it derives no conflict. -/
def badLastStep : List Step := [.add (nat_lit 237) [] [nat_lit 235, nat_lit 234]]

theorem satCertificate : checkProof cnf (steps ++ lastStep) = true := by decide +kernel

example : checkProof cnf (steps ++ badLastStep) = false := by decide +kernel

open Lean Meta in
set_option debug.skipKernelTC true in
run_meta do
  let steps ← mkAppM ``HAppend.hAppend #[mkConst ``steps, mkConst ``badLastStep]
  let type ← mkEq (mkApp2 (mkConst ``checkProof) (mkConst ``cnf) steps) (mkConst ``Bool.true)
  addDecl (.thmDecl { name := `satCertificateBad, levelParams := [], type,
                      value := ← mkEqRefl (mkConst ``Bool.true) })
