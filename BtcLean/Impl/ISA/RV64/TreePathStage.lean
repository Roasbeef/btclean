import BtcLean.Impl.ISA.HandlerPhase

/-!
  # The start of the script part of verifyWitnessProgram on RV64

  The function has checked the commitment and the opcodes of a tapscript. It has a
  new object with the Taproot data, and the engine points to it. The rest of the
  function works on the stacks of the engine.

  Checked claims:
  * `tapStage`: the function finds its frame, its inputs and the main stack. The Taproot
    data are new inputs, except for the leaf hash and the two counters.
  * `tapOwned`: the function may write the leaf hash and the counters.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The pointer to the Taproot data in the engine. -/
abbrev dataField (vm : Word) : Word × Nat := (vm + word 424, 8)

/-- The Taproot data outside of the leaf hash and the two counters, and the pointer to
them. -/
def TapInput (vm o x : Word) : Prop :=
  Hits (o, 24) x ∨ Hits (o + word 64, 8) x ∨ Hits (dataField vm) x

variable {G : Ground} {f o : Word} {d cost : Nat} {m : Memory}

/-- A part of an object. -/
private theorem part {b x : Word} {k n size : Nat} (hit : Hits (b + word k, n) x)
    (fits : k + n ≤ size) : ∃ i < size, x = b + word i := by
  obtain ⟨i, lt, rfl⟩ := hit.offset
  dsimp only at lt
  exact ⟨k + i, by omega, by simp only [word, BitVec.add_assoc, BitVec.ofNat_add]⟩

/-- The input bytes of the Taproot data are bytes of the object. -/
private theorem TapInput.cases {x : Word} (mem : TapInput G.vm o x) :
    (∃ i < 72, x = o + word i) ∨ Hits (dataField G.vm) x := by
  rcases mem with hit | hit | hit
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    exact .inl ⟨i, by dsimp only at lt; omega, rfl⟩
  · exact .inl (part hit (by decide))
  · exact .inr hit

/-- The stage of the script part. The Taproot data, except for the leaf hash and the
two counters, and the pointer to them are new inputs. -/
theorem tapStage (stage : Stage G ⟨f + word 384, 384 + d, 48⟩ G.start)
    (spent : GoSpent G.H (f + word 384) [(f + word 384 + word 8, 32), dataField G.vm] cost
      G.start m)
    (field : GoOwned G.p G.H ⟨f + word 384, 384 + d, 48⟩ G.I (dataField G.vm).1 8 G.start)
    (away : ∀ x, Hits (dataField G.vm) x → Outside (home G) x)
    (free : ∀ i < 72, ¬G.H.live G.start (o + word i))
    (used : ∀ i < 72, G.H.live m (o + word i)) :
    Stage (G.later (TapInput G.vm o) m) ⟨f, d, 432⟩ m := by
  have down : StackArea.callee ⟨f + word 384, 384 + d, 48⟩ 384 d 432 = ⟨f, d, 432⟩ :=
    congrArg (fun b => (⟨b, d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _)
  have spare : ∀ x, G.I x →
      Outside [(f + word 384 + word 8, 32), dataField G.vm] x := by
    intro x mem r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact stage.frame.spare (l := 8) (n := 32) (by dsimp only; decide) x mem
    · exact field.apart x mem
  have late : Stage G ⟨f, d, 432⟩ m := by
    have s : Stage G ⟨f + word 384, 384 + d, 48⟩ m := { stage with
      frame := spent.frame stage.frame spare
      depth := stage.depth.after spent.grown
      rows := stage.rows.after spent.grown }
    have c := s.callee (k := 384) (d := d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega) rfl
    rwa [down] at c
  have early : Stage G ⟨f, d, 432⟩ G.start := by
    have c := stage.callee (k := 384) (d := d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega) rfl
    rwa [down] at c
  have field' : GoOwned G.p G.H ⟨f, d, 432⟩ G.I (dataField G.vm).1 8 m := by
    have c := field.callee stage.frame (k := 384) (d := d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega)
    rw [down] at c
    exact c.after spent.grown
  refine late.later (fun x mem => ?_) (fun x mem => ?_) fun x mem => ?_
  · rcases mem.cases with ⟨i, lt, rfl⟩ | hit
    · exact early.frame.used.free_off early.frame.held (free i lt)
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact field'.off.2 i lt
  · rcases mem.cases with ⟨i, lt, rfl⟩ | hit
    · exact GoHeap.fresh_safe early.frame.used.whole (free i lt) (used i lt)
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact field'.safe.2 i lt
  · rcases mem.cases with ⟨i, lt, rfl⟩ | hit
    · intro r one
      simp only [home, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact early.depth.clear (free i lt)
      · exact early.rows.clear (free i lt)
    · exact away x hit

/-- A part of the new object that is no input belongs to the function. -/
theorem tapOwned {k n : Nat} (stage : Stage G ⟨f + word 384, 384 + d, 48⟩ G.start)
    (object : Span G.p.readable o 72 ∧ Span G.p.writable o 72)
    (field : Span (G.H.live G.start) (dataField G.vm).1 8)
    (free : ∀ i < 72, ¬G.H.live G.start (o + word i))
    (used : ∀ i < 72, G.H.live m (o + word i)) (place : 24 ≤ k ∧ k + n ≤ 64) :
    GoOwned G.p G.H ⟨f, d, 432⟩ (G.later (TapInput G.vm o) m).I (o + word k) n m := by
  have down : StackArea.callee ⟨f + word 384, 384 + d, 48⟩ 384 d 432 = ⟨f, d, 432⟩ :=
    congrArg (fun b => (⟨b, d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _)
  have early : Stage G ⟨f, d, 432⟩ G.start := by
    have c := stage.callee (k := 384) (d := d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega) rfl
    rwa [down] at c
  have slot {i : Nat} : o + word k + word i = o + word (k + i) := by
    simp only [word, BitVec.add_assoc, BitVec.ofNat_add]
  have leaf : GoOwned G.p G.H ⟨f, d, 432⟩ G.I (o + word k) n m :=
    .fresh early.frame (object.1.field k n (by omega)) (object.2.field k n (by omega))
      (fun i lt => slot ▸ free _ (by omega)) fun i lt => slot ▸ used _ (by omega)
  refine { leaf with apart := fun x one => one.elim (leaf.apart x) fun new => ?_ }
  refine Nat.le_of_not_lt fun hit => ?_
  obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (o + word k, n)) hit
  dsimp only at lt
  rw [slot] at new
  have low : (o + word (k + i) - o).toNat = k + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  rcases new with other | other | other
  · dsimp only [Hits] at other
    omega
  · obtain ⟨j, small, eq⟩ := other.offset
    dsimp only at small eq
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, ← word] at eq
    rw [← eq, BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat] at low
    omega
  · obtain ⟨j, small, eq⟩ := other.offset
    exact free _ (show k + i < 72 by omega) (eq ▸ field.2 j small)

end BtcLean.Impl.ISA.RV64.WitnessTree
