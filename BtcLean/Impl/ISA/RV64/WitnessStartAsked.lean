import BtcLean.Impl.ISA.RV64.WitnessStartSeated

/-!
  # The premises of a call of verifyWitnessProgram on RV64

  Checked claims:
  * `Asked.now`: the words of the program stay in the engine.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Stage home)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The premises of a call with a program of version zero. The amount `turn` pays for the
errors of the parser, and `copy` for a copy of the stack. -/
structure Asked (A : Ask) (lib : Library) (e depth fee turn copy : Nat) : Prop extends
    Seated A lib e depth fee where
  /-- The return address is even. -/
  even : A.link &&& ~~~1 = A.link
  /-- It holds a version-zero program. -/
  known : Known A.G.p A.G.start A.G.vm A.prog A.program.length
  /-- The words of the program are in use, outside of all that the function changes. -/
  fields : GoOwned A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.I (A.G.vm + 384) 32 A.G.start ∧
    ∀ r ∈ A.rs, Apart r (A.G.vm + 384, 32)
  /-- The version of the output script is zero. -/
  version : Span A.G.I (A.G.vm + 80) 2 ∧ readLE A.G.start (A.G.vm + 80) 2 = 0
  /-- The program. -/
  program : Span (Seen A.G.p A.G.I) A.prog A.program.length ∧
    ∀ i (h : i < A.program.length), A.G.start (A.prog + word i) = A.program[i].toBitVec
  /-- The program has a Go length. -/
  short : A.program.length < 2 ^ 63
  /-- A valid assertion cache is there for each memory with room for the key hash
  script. -/
  cached : ∀ m, WitnessKeyHash.payCost A.G.H ≤ A.G.H.room m → writerAssert.Cached A.G.p A.G.H m
  /-- The errors of the parser. -/
  turns : ∀ n ≤ 128, A.G.H.charge n + A.G.H.charge 24 ≤ turn
  /-- A copy of the stack. -/
  copies : ∀ n ≤ 1000, A.G.H.charge (24 * n) ≤ copy
  /-- There is enough heap. -/
  rich : WitnessKeyHash.payCost A.G.H + turn + A.G.H.charge 96 + A.G.H.charge 24 + copy +
    A.G.H.charge 24 ≤ A.G.H.room A.G.start
  /-- The number of items is that of the witness. -/
  total : A.total = A.items.length

variable {A : Ask} {lib : Library} {e depth fee turn copy d cost : Nat} {m : Memory}
  {J : Word → Prop} {rs own : List (Word × Nat)} {l : List (Nat × Word)}

/-- The ranges that the function writes itself are among those that change. -/
theorem Ask.own_rs : ∀ r ∈ A.own, r ∈ A.rs := fun _ => List.mem_append_left _

/-- The frame of the function lies outside of the program words. -/
theorem Asked.away (H : Asked A lib e depth fee turn copy) :
    Btcd.RiscV.DisjointRead A.f 432 (A.G.vm + 384) 32 := by
  have f := H.stage.frame
  have g := f.callee (k := 384) (d := A.d) (top := 432) (by dsimp only; omega)
    (by dsimp only; omega) rfl
  have o := H.fields.1.callee f (k := 384) (d := A.d) (top := 432) (by dsimp only; omega)
    (by dsimp only; omega)
  have := o.frame g (off := 0) (l := 432) le_rfl
  rwa [show StackArea.callee ⟨A.f + word 384, 384 + A.d, 48⟩ 384 A.d 432 = ⟨A.f, A.d, 432⟩ from
    congrArg (fun b => (⟨b, A.d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _),
    show A.f + word 0 = A.f from BitVec.add_zero _] at this

/-- The engine still holds the program. -/
theorem Asked.now (H : Asked A lib e depth fee turn copy)
    (P : Handler.Phase A.G J A.f d 384 32 rs own A.G.start cost l m) (sub : ∀ r ∈ rs, r ∈ A.rs) :
    Known A.G.p m A.G.vm A.prog A.program.length ∧ readLE m (A.G.vm + 80) 2 = 0 := by
  have same : ∀ x, Hits (A.G.vm + 384, 32) x → m x = A.G.start x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine P.spent.kept _ (H.fields.1.safe.2 i lt) fun r mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · have := H.stage.frame.held.off_high (off := 8) (n := 32) (H.fields.1.off.2 i lt)
        (by dsimp only; omega)
      rwa [show A.f + word 384 + word 8 = A.f + word (384 + 8) from BitVec.add_assoc _ _ _] at this
    · exact Nat.le_of_not_lt fun other => H.fields.2 r (sub r mem) _ other hit
  have span : Span (fun x => Hits (A.G.vm + 384, 32) x) (A.G.vm + 384) 32 :=
    ⟨H.fields.1.read.1, fun i lt => hits_offset lt⟩
  have at_ (o : Nat) (fits : o + 8 ≤ 32) :
      readLE m (A.G.vm + 384 + word o) 8 = readLE A.G.start (A.G.vm + 384 + word o) 8 :=
    Taproot.read_kept same (span.field o 8 fits)
  have one := at_ 0 (by decide)
  have two := at_ 8 (by decide)
  have three := at_ 16 (by decide)
  rw [show A.G.vm + 384 + word 0 = A.G.vm + 384 from BitVec.add_zero _] at one
  rw [show A.G.vm + 384 + word 8 = A.G.vm + 392 from BitVec.add_assoc _ _ _] at two
  rw [show A.G.vm + 384 + word 16 = A.G.vm + 400 from BitVec.add_assoc _ _ _] at three
  have k := H.known
  exact ⟨⟨k.1, k.2.1, two.trans k.2.2.1, k.2.2.2.1, three.trans k.2.2.2.2.1,
    one.trans k.2.2.2.2.2⟩, (Taproot.read_kept P.same H.version.1).trans H.version.2⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
