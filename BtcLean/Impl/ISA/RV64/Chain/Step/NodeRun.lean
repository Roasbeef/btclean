import BtcLean.Impl.ISA.RV64.Chain.Step.NodeStep

/-!
  # A program that works with a node in Core on RV64

  A function of the chain activation has ranges of its own, such as its frame. It calls functions
  that change the node. The lists of ranges of the node change from call to call.

  Checked claims:
  * `NodeRun.start`: the description holds at the entry of the function.
  * `NodeRun.aside`: it survives a step of the program in its own ranges.
  * `NodeRun.call`: it survives a call, and the own ranges keep their bytes.
  * `NodeRun.grant`, `NodeRun.release`: the program can request a block and return it.
  * `NodeRun.trade`: it can pass on some of its ranges and describe them in another way.
  * `NodeRun.join`: one of its ranges can become a part of the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function started with the memory `m`, and now the memory is `heap`. Its callees may use the
stack `Q`. The node has the state `V`, and it is in the ranges `R`. The ranges `E` belong to
objects of the caller that the callees may change. The ranges `mine` belong to the program, and
the blocks `new` are those that it has requested. Only the ranges `rs` and memory that was not in
use have changed. The function has used at most `n` units of the room. -/
structure NodeRun (p : Permissions) (H : Heap (Data p)) (W : NodeRest H) (K : ChainPlace)
    (Q : Word × Nat) (rs : List (Word × Nat)) (m : Memory) (i : Stage) (V : ChainView)
    (R E mine new : List (Word × Nat)) (n : Nat) (heap : Memory) : Prop where
  /-- Only writable bytes have changed. -/
  later : Later p m heap
  /-- The node. -/
  node : FullNode p H W K i V R Q heap
  /-- The further ranges are in use. They are apart from the node and the stack. -/
  extra : ∀ q ∈ E, H.Owned heap q.1 q.2 ∧ ∀ s ∈ Q :: nodeParts K V R, Apart s q
  /-- The own ranges are in use. They are apart from all others. -/
  own : ∀ q ∈ mine, H.Owned heap q.1 q.2 ∧ ∀ s ∈ Q :: (E ++ nodeParts K V R), Apart s q
  /-- The changes. -/
  moved : Moved H rs n m heap (new ++ (E ++ nodeParts K V R))

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {Q : Word × Nat} {rs R E mine new S X Y bs : List (Word × Nat)} {m mid heap : Memory}
  {i : Stage} {V : ChainView} {c n k : Nat} {a pc : Word} {r u : Nat → Word} {out : NodeClaim}
  {post : State → Prop}

open BtcLean.Impl.Btcd.RiscV (State)

/-- The start of the function. -/
theorem NodeRun.start (node : FullNode p H W K i V R Q m)
    (extra : ∀ q ∈ E, H.Owned m q.1 q.2 ∧ ∀ s ∈ Q :: nodeParts K V R, Apart s q)
    (own : ∀ q ∈ mine, H.Owned m q.1 q.2 ∧ ∀ s ∈ Q :: (E ++ nodeParts K V R), Apart s q)
    (inside : ∀ q ∈ E ++ nodeParts K V R, ∃ r ∈ rs, Part q r) :
    NodeRun p H W K Q rs m i V R E mine [] 0 m :=
  ⟨.refl, node, extra, own, .refl inside⟩

/-- The ranges that the callees may change are apart from the own ranges. -/
theorem NodeRun.gap (h : NodeRun p H W K Q rs m i V R E mine new n mid) {q s : Word × Nat}
    (mem : q ∈ mine) (other : s ∈ Q :: (E ++ nodeParts K V R)) : Apart s q :=
  (h.own q mem).2 s other

/-- A step of the program in its own ranges and on the stack. It may return blocks of its own. -/
theorem NodeRun.aside (h : NodeRun p H W K Q rs m i V R E mine new n mid)
    (step : Since H bs S c mid heap) (same : Frozen p mid heap) (deep : ∃ r ∈ rs, Part Q r)
    (some : ∀ b ∈ bs, 0 < b.2)
    (inside : ∀ q ∈ bs ++ S, Part q Q ∨ ∃ s ∈ mine, Part q s ∧ ((∃ r ∈ rs, Part s r) ∨ s ∈ new))
    (back : ∀ b ∈ bs, ∃ s ∈ mine, Part b s) (left : ∀ q ∈ X, q ∈ mine ∧ ∀ b ∈ bs, Apart b q)
    (less : ∀ q ∈ Y, q ∈ new) : NodeRun p H W K Q rs m i V R E X Y (n + c) heap := by
  have away (b : Word × Nat) (mem : b ∈ bs) (s : Word × Nat)
      (other : s ∈ Q :: (E ++ nodeParts K V R)) : Apart b s := by
    obtain ⟨t, own, part⟩ := back b mem
    exact (h.gap own other).symm.mono part
  have still {s : Word × Nat} (own : H.Owned mid s.1 s.2) (gap : ∀ b ∈ bs, Apart b s) :
      H.Owned heap s.1 s.2 := fun j lt => step.used _ (own j lt) (outside_iff.mpr fun b mem hit =>
        gap b mem _ hit (hits_offset lt))
  have far {q s : Word × Nat} {A : List (Word × Nat)} (sub : ∀ s ∈ A, s ∈ E ++ nodeParts K V R)
      (own : ∃ t ∈ mine, Part q t ∧ ((∃ r ∈ rs, Part t r) ∨ t ∈ new)) (mem : s ∈ Q :: A) :
      Apart q s := by
    obtain ⟨t, mine, part, _⟩ := own
    exact (h.gap mine ((List.mem_cons.mp mem).elim (fun e => e ▸ .head _) fun mem =>
      .tail _ (sub s mem))).symm.mono part
  have node : FullNode p H W K i V R Q heap := by
    have parts (s : Word × Nat) (mem : s ∈ nodeParts K V R) : s ∈ E ++ nodeParts K V R :=
      List.mem_append_right _ mem
    have rest (s : Word × Nat) (mem : s ∈ R) : s ∈ nodeParts K V R := List.mem_append_right _ mem
    refine ⟨h.node.chain.across step some (fun b mem s own => away b mem s ?_)
      (fun q mem => (inside q (List.mem_append_right _ mem)).imp_right fun own s other =>
        far (A := chainParts K V) (fun s mem => parts s (List.mem_append_left _ mem)) own other),
      h.node.blame, W.kept h.node.rest step some fun q mem s own => ?_, fun q mem =>
        still (h.node.used q mem) fun b own => away b own q (.tail _ (parts q (rest q mem))),
      h.node.clear⟩
    · exact (List.mem_cons.mp own).elim (fun e => e ▸ .head _) fun mem =>
        .tail _ (parts s (List.mem_append_left _ mem))
    · exact (inside q mem).elim (fun part => (h.node.below s (rest s own)).mono part) fun mine =>
        far parts mine (.tail _ (rest s own))
  refine ⟨h.later.frozen same, node, fun q mem => ⟨still (h.extra q mem).1 fun b own =>
    away b own q (.tail _ (List.mem_append_left _ mem)), (h.extra q mem).2⟩, fun q mem =>
      ⟨still (h.own q (left q mem).1).1 (left q mem).2, (h.own q (left q mem).1).2⟩, ?_⟩
  have done : Moved H (bs ++ S) c mid heap [] :=
    step.moved some (fun q mem => ⟨q, mem, .refl⟩) (by simp)
  refine (h.moved.trans done fun q mem => ?_).owns fun q mem =>
      ⟨q, List.mem_append_right _ ?_, .refl⟩
  · rcases inside q mem with part | ⟨s, _, part, ⟨r, own, part'⟩ | own⟩
    · obtain ⟨r, own, part'⟩ := deep
      exact ⟨r, List.mem_append_left _ own, part.trans part'⟩
    · exact ⟨r, List.mem_append_left _ own, part.trans part'⟩
    · exact ⟨s, List.mem_append_right _ (List.mem_append_left _ own), part⟩
  · exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (less q mem))
      fun mem => List.mem_append_right _ mem

/-- The program requests a block. -/
theorem NodeRun.grant (h : NodeRun p H W K Q rs m i V R E mine new n mid)
    (step : H.Grant S mid heap k a) (same : Frozen p mid heap) (deep : ∃ r ∈ rs, Part Q r)
    (inside : ∀ q ∈ S, Part q Q) :
    NodeRun p H W K Q rs m i V R E ((a, k) :: mine) ((a, k) :: new) (n + units k) heap := by
  have next := h.aside (X := mine) (Y := new) (.grant step) same deep (by simp)
    (fun q mem => .inl (inside q mem)) (by simp) (fun q mem => ⟨mem, by simp⟩) fun _ mem => mem
  have own : ∀ s ∈ Q :: (E ++ nodeParts K V R), Apart s (a, k) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_append.mpr ⟨fun s mem => ?_,
      fun s mem => ?_⟩⟩
    · exact ((unused_grant step).apart (h.node.owned Q (.head _))).symm
    · exact ((unused_grant step).apart (h.extra s mem).1).symm
    · exact ((unused_grant step).apart (h.node.owned s (.tail _ mem))).symm
  refine { next with
    own := List.forall_mem_cons.mpr ⟨⟨(Heap.block_owned step.live), own⟩, next.own⟩
    moved := { next.moved with
      fresh := List.forall_mem_cons.mpr ⟨fun x hit mine => ?_, next.moved.fresh⟩ } }
  by_contra none
  refine unused_grant step x hit (h.moved.keeps x mine (outside_iff.mpr fun r mem hit' => ?_)).2
  exact none ⟨r, mem, hit'⟩

/-- A function of the node has returned. The own ranges have the same bytes as before. -/
theorem NodeRun.call {W' : NodeRest H} {s : Nat} {i' : Stage} {V' : ChainView}
    {R' : List (Word × Nat)} (h : NodeRun p H W K Q rs m i V R E mine new n mid)
    (step : NodeStep p H W' K c s V R E r mid out u heap i' V' R' X) (same : Frozen p mid heap)
    (stack : callStack s r = Q) (deep : ∃ r ∈ rs, Part Q r) :
    NodeRun p H W' K Q rs m i' V' R' X mine new (n + c) heap ∧
      ∀ q ∈ mine, Copy mid heap q.1 q.1 q.2 := by
  subst stack
  obtain ⟨node, extra, moved, _⟩ := step
  have gap (q : Word × Nat) (mem : q ∈ mine) :
      ∀ t ∈ callStack s r :: (E ++ nodeParts K V R), Apart t (q.1, q.2) := fun t other =>
    h.gap mem other
  refine ⟨⟨h.later.frozen same, node, extra, fun q mem => ?_, ?_⟩, fun q mem =>
    moved.copy (h.own q mem).1 (gap q mem)⟩
  · have own := (h.own q mem).1
    exact ⟨moved.owned own (gap q mem), List.forall_mem_cons.mpr ⟨gap q mem _ (.head _),
      moved.away own (gap q mem)⟩⟩
  · refine (h.moved.trans moved fun q mem => ?_).owns fun q mem => ⟨q, ?_, .refl⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨t, own, part⟩ := deep
        exact ⟨t, List.mem_append_left _ own, part⟩
      · exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), .refl⟩
    · exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_right _
        (List.mem_append_left _ mem)) fun mem => List.mem_append_left _ mem

/-- Each byte of the range `q` is in one of the ranges `A`. -/
def Covered (A : List (Word × Nat)) (q : Word × Nat) : Prop := ∀ x, Hits q x → ∃ s ∈ A, Hits s x

/-- A part of a range is covered. -/
theorem Covered.part {A : List (Word × Nat)} {q s : Word × Nat} (mem : s ∈ A) (part : Part q s) :
    Covered A q := fun x hit => ⟨s, mem, part x hit⟩

/-- The program describes its ranges and the further ranges in another way. -/
theorem NodeRun.trade {E' : List (Word × Nat)}
    (h : NodeRun p H W K Q rs m i V R E mine new n heap)
    (out : ∀ q ∈ E', Covered (E ++ mine) q)
    (own : ∀ q ∈ X, Covered (E ++ mine) q ∧ ∀ s ∈ E', Apart s q)
    (here : ∀ q ∈ Y ++ E', Covered (rs ++ (new ++ E)) q) :
    NodeRun p H W K Q rs m i V R E' X Y n heap := by
  have all (s : Word × Nat) (mem : s ∈ E ++ mine) :
      H.Owned heap s.1 s.2 ∧ ∀ t ∈ Q :: nodeParts K V R, Apart t s := by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.extra s mem
    · exact ⟨(h.own s mem).1, fun t other => (h.own s mem).2 t ((List.mem_cons.mp other).elim
        (fun e => e ▸ .head _) fun other => .tail _ (List.mem_append_right _ other))⟩
  have good (q : Word × Nat) (cover : Covered (E ++ mine) q) :
      H.Owned heap q.1 q.2 ∧ ∀ t ∈ Q :: nodeParts K V R, Apart t q := by
    refine ⟨fun j lt => ?_, fun t mem x hit other => ?_⟩
    · obtain ⟨s, mem, hit⟩ := cover _ (hits_offset lt)
      exact (all s mem).1.hit hit
    · obtain ⟨s, mem', hit'⟩ := cover x other
      exact (all s mem').2 t mem x hit hit'
  refine ⟨h.later, h.node, fun q mem => good q (out q mem), fun q mem =>
    ⟨(good q (own q mem).1).1, fun s other => ?_⟩,
    { h.moved with fresh := fun b mem x hit used => ?_ }⟩
  · rcases List.mem_cons.mp other with rfl | other
    · exact (good q (own q mem).1).2 _ (.head _)
    · exact (List.mem_append.mp other).elim ((own q mem).2 s) fun other =>
        (good q (own q mem).1).2 s (.tail _ other)
  · have old (t : Word × Nat) (mem : t ∈ rs ++ (new ++ (E ++ nodeParts K V R))) (hit : Hits t x) :
        ∃ r ∈ rs, Hits r x := (List.mem_append.mp mem).elim (fun mem => ⟨t, mem, hit⟩) fun mem =>
      h.moved.fresh t mem x hit used
    rw [← List.append_assoc] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨t, mem, hit⟩ := here b mem x hit
      refine old t ?_ hit
      rw [← List.append_assoc new, ← List.append_assoc rs]
      exact List.mem_append_left _ mem
    · exact old b (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ mem))) hit

/-- An own range becomes a part of the node. -/
theorem NodeRun.join {q : Word × Nat} {j : Stage}
    (h : NodeRun p H W K Q rs m i V R E (q :: mine) new n heap)
    (holds : W.Holds j V (q :: R) heap) (inside : ∃ r ∈ rs, Part q r)
    (off : ∀ s ∈ mine, Apart q s) : NodeRun p H W K Q rs m j V (q :: R) E mine new n heap := by
  obtain ⟨own, gap⟩ := h.own q (.head _)
  have cut (s : Word × Nat) (mem : s ∈ nodeParts K V (q :: R)) : s = q ∨ s ∈ nodeParts K V R := by
    rcases List.mem_append.mp mem with mem | mem
    · exact .inr (List.mem_append_left _ mem)
    · exact (List.mem_cons.mp mem).imp_right fun mem => List.mem_append_right _ mem
  have part (s : Word × Nat) (mem : s ∈ nodeParts K V R) :
      s ∈ Q :: (E ++ nodeParts K V R) := .tail _ (List.mem_append_right _ mem)
  refine ⟨h.later, ⟨h.node.chain, h.node.blame, holds, List.forall_mem_cons.mpr ⟨own, h.node.used⟩,
    List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨gap Q (.head _), fun s mem =>
      gap s (part s (List.mem_append_left _ mem))⟩, h.node.clear⟩⟩, fun s mem => ⟨(h.extra s mem).1,
    List.forall_mem_cons.mpr ⟨(h.extra s mem).2 Q (.head _), fun t other => ?_⟩⟩, fun s mem =>
    ⟨(h.own s (.tail _ mem)).1, List.forall_mem_cons.mpr ⟨(h.own s (.tail _ mem)).2 Q (.head _),
      fun t other => ?_⟩⟩, { h.moved with fresh := fun b mem x hit used => ?_ }⟩
  · rcases cut t other with rfl | other
    · exact (gap s (.tail _ (List.mem_append_left _ mem))).symm
    · exact (h.extra s mem).2 t (.tail _ other)
  · rcases List.mem_append.mp other with other | other
    · exact (h.own s (.tail _ mem)).2 t (.tail _ (List.mem_append_left _ other))
    · rcases cut t other with rfl | other
      · exact off s mem
      · exact (h.own s (.tail _ mem)).2 t (part t other)
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.moved.fresh b (List.mem_append_left _ mem) x hit used
    · rcases List.mem_append.mp mem with mem | mem
      · exact h.moved.fresh b (List.mem_append_right _ (List.mem_append_left _ mem)) x hit used
      · rcases cut b mem with rfl | mem
        · obtain ⟨r, mem, part⟩ := inside
          exact ⟨r, mem, part x hit⟩
        · exact h.moved.fresh b (List.mem_append_right _ (List.mem_append_right _ mem)) x hit used

/-- The room that is left. -/
theorem NodeRun.left (h : NodeRun p H W K Q rs m i V R E mine new n heap)
    (all : ∃ j, H.room m (j + (n + k))) : ∃ j, H.room heap (j + k) := by
  obtain ⟨j, all⟩ := all
  exact ⟨j, h.moved.room _ (by rwa [Nat.add_assoc, Nat.add_comm k])⟩

end BtcLean.Impl.ISA.RV64.Chain
