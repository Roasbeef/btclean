import BtcLean.Impl.ISA.X86.PayToHashAppend
import BtcLean.Impl.ISA.X86.WitnessStartSite

/-!
  # A list of scripts with a free row on x86-64

  Checked claims:
  * If the list of scripts has a free row, then verifyWitnessProgram does not ask
    for a longer list.
  * A store to a row that is new, or that the function may write, keeps the facts
    on the frame and on the engine.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (fresh_store)

set_option maxRecDepth 32768

/-- The list has a free row, and the function takes it. -/
def Fits (c : Site) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room : Word}
    {depth count len cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : Setup},
    Kept p H layout sp g depth I start first
      (c.slice data room len (spilled vm wit cap link count)) cost s.mem →
    Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main) →
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p →
    Runs (here + word c.parsed) sp g s → s.regs 0 = 0 → v.count < v.limit ∧ v.limit < 2 ^ 31 →
    CheckedArrives p s fun u => Runs (here + word c.roomy) sp g u ∧ u.mem = s.mem ∧
      u.regs 0 = vm ∧ u.regs 2 = v.list ∧ u.regs 3 = word (v.count + 1)

/-- Run the test of the capacity. -/
macro (name := startFit) "start_fit" roomy:num : tactic => `(tactic| (
  intro p H sp g link vm main wit cap data room depth count len cost I start first s v h e code
    user run r0 full
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have more : word v.count + 1 = word (v.count + 1) := by simp [word, BitVec.ofNat_add]
  refine from_pc run.pc ?_
  go_step text $roomy run [r0]
  rw [ite_eq_right (by decide)]
  go_step text $roomy run [known% h 392 8 vm, field% e 128 8 (v.list),
    field% e 136 8 (word v.count), field% e 144 8 (word v.limit)]
  refine ⟨h.get user 392 8 (by decide), e.get user 144 8 (by decide),
    e.get user 136 8 (by decide), e.get user 128 8 (by decide), ?_⟩
  rw [ite_eq_left (by
    have := full
    rw [more, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [word, BitVec.toNat_ofNat]
    omega)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl, rfl, more⟩))

/-- The place for a key hash. -/
theorem short_fits : Fits short := by start_fit 328

/-- The place for a script hash. -/
theorem long_fits : Fits long := by start_fit 999

/-- A store of the function into a row that is new, or that the function may write. -/
theorem row_store {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g vm main : Word}
    {depth cost : Nat} {I : Word → Prop} {start first : Memory} {L : Layout} {l E : Fields}
    {o x base pc fs : Word} {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags} {m : Memory}
    {post : State → Prop} {size : Nat} (user : Canonical p)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E) (text : Linked p I start (base, code))
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (place : (∀ i, i < size → ¬H.live first (o + word i)) ∨ (o, size) ∈ rs)
    (apart : DisjointRead vm 440 o size) (j k : Nat) (fits : j + k ≤ size)
    (run : ∀ q, q = storeLE k m (o + word j) x →
      Stage p H L rs sp g depth I start first l cost q →
      Engine p H ⟨sp, depth, L.top⟩ I q vm main E → GoOwned p H ⟨sp, depth, L.top⟩ I o size q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word j) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (o + word j) x, fs⟩ post := by
  rcases place with free | listed
  · exact fresh_store user b e text own free apart j k fits run
  have writes : Changes [(o, size)] m (storeLE k m (o + word j) x) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have effect := own.own (C := writerAssert) (List.mem_singleton_self _) writes
  have kept := b.step effect (fun q one => by rw [List.mem_singleton.mp one]; exact listed)
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨user.write (own.write.field _ _ fits), run _ rfl kept
    (e.after effect fun q mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact apart.flip.field q.1 q.2.1 (e.inside q mem))
    (own.after effect.grown) (text.now kept.kept.frame)⟩

end BtcLean.Impl.ISA.X86.WitnessStart
