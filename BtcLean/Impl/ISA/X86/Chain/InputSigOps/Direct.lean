import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Next
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Calls
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Start
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps

/-!
# The witness program of the spent output on x86-64

`CountWitnessSigOps` first tests if the script of the spent output is a witness
program.

Checked claims:

* `inputDirect`: the function has the count of the program, or it goes on with
  the test for a script hash.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldScript HeldVector Since changes_copy changes_frozen
  changes_parts inputCost program_rest taken_part vector_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (witnessProgram? witnessSigOps)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r : Nat → Word} {sig lock : List UInt8} {witness : List (List UInt8)} {flags : Script.Flags}
  {m : Memory}

/-- The function looks at a script hash output. The vector for the program has
no block. -/
def InputOther (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (lock : List UInt8) (s : Word) (m : Memory) : State → Prop :=
  Reached (coreAMD64CountWitnessSigOpsBase + 224#64) fs fun u heap => InputRegs r u ∧
    u 12 = r 6 ∧ u 13 = r 7 ∧ InputSaved p fs r m heap ∧
      HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m 0 [] 0#64 0 heap ∧
        HeldScript (user p) H (r 6) lock s heap

set_option maxRecDepth 65536 in
/-- The test of the script of the spent output. -/
theorem inputDirect (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) {t : State}
    (now : InputReady p fs r m t) :
    Leads p lib t fun t => (∃ v program, witnessProgram? lock = some (v, program) ∧
      InputCounted p H fs r m (witnessSigOps v program witness)
        (lock.length + (witness.getLast?.getD []).length) t) ∨
      witnessProgram? lock = none ∧ InputOther p H fs r lock s m t := by
  obtain ⟨_, u, g, heap, _⟩ := t
  obtain ⟨at_, tls, u4, u3, u12, u13, df, saved, old⟩ := now
  dsimp only at at_ tls u4 u3 u12 u13 df saved old
  subst at_ tls
  have stack := site.stack
  have taken := site.taken
  have offLock := site.offLock
  have offText := site.offText
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have code' := saved.code .countWitnessSigOps
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 48)] heap mid ∧
    readLE mid (r 4 - 192#64) 8 = 8555068#64 ∧ readLE mid (r 4 - 168#64) 8 = 0#64 ∧
      readLE mid (r 4 - 160#64) 8 = 0#64 ∧ readLE mid (r 4 - 152#64) 8 = 0#64)
        ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, one, two, three⟩
  have zone : Owned (reads p) (writes p) 8 (r 4 - 192#64, 48) := by region
  have still := changes_frozen (p := user p) stores (by simpa using zone.write)
  have saved := saved.copied host still (changes_copy stores (by simpa using by region))
  have since : Since H [] [(r 4 - 4392#64, 4392)] 0 m mid :=
    Since.changes (old.trans (changes_parts stores (by simpa using by region)))
      (by simpa using mine)
  have same := (changes_frozen (p := user p) old (by simpa using stack.write)).trans still
  have lockAt := site.lockAt.after since (by simpa using offLock.mono (by region))
    (by simpa using offText.mono (by region))
  have held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m 0 [] 0#64 0 mid :=
    ⟨vector_empty one (by x_fact) (by x_fact), fun x hit => absurd hit (Nat.not_lt_zero _),
      since, same⟩
  clear stores still old
  have now := since.owned taken
  have code := saved.code
  have callees := saved.callees
  have room : ∃ k, H.room mid (k + lock.length) := by
    obtain ⟨k, all⟩ := site.room
    refine ⟨k + 3 * sig.length + (witness.getLast?.getD []).length, since.room _ ?_⟩
    unfold inputCost at all
    rwa [show k + 3 * sig.length + (witness.getLast?.getD []).length + lock.length + 0 =
      k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  refine inputProgram host cover code stack now one lockAt (offLock.mono (by region))
    (offText.mono (by region)) room ret (by x_side) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) ?_
  intro q g' out q4 kept df fixed back
  have q3 : q 3 = r 2 := by x_fact
  have q5 : q 5 = r 4 - 168#64 := by x_fact
  have q12 : q 12 = r 6 := by x_fact
  have q13 : q 13 = r 7 := by x_fact
  have q14 : q 14 = r 4 - 184#64 := by x_fact
  clear kept
  rcases back with ⟨no, q0, changes⟩ | ⟨v, program, b, c, yes, q0, version, vector, fresh, step⟩
  · have step := Since.changes (H := H) changes (by simpa using taken_part now (by region))
    obtain ⟨saved, held⟩ := input_below host stack mine (by region) saved held changes (by region)
    have lockAt := lockAt.after step (by simpa using offLock.mono (by region))
      (by simpa using offText.mono (by region))
    clear changes fixed step one two three ret
    have code' := saved.code .countWitnessSigOps
    x_run code' 224
    exact .done (.inr ⟨no, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩,
      by x_fact, by x_fact, saved, held, lockAt⟩)
  · refine .mono ?_ fun _ done => .inl ⟨v, program, yes, done⟩
    have inside : ∀ x ∈ inputRanges r, Part x (r 4 - 4392#64, 4392) := by
      simpa [inputRanges] using ⟨by region, by region, by region⟩
    have saved := saved.gone host fixed step (taken_part now (by region))
      (by simpa [inputRanges] using ⟨by region, by region, by region⟩)
    have fresh := fresh.since since
    have since := since.trans step (by simp) fun x mem => .inl ⟨_, .head _, inside x mem⟩
    have held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m lock.length program b c
        out := ⟨vector, fresh, since.less (by omega), same.trans fixed⟩
    clear fixed step one two three lockAt now vector fresh since inside ret
    have small := (program_rest yes).2.2.1
    have live := host.live (a := r 2) (by have := site.items.header.user.1; region)
    have code' := saved.code .countWitnessSigOps
    x_run code'
    x_run code'
    rw [ite_eq_right live]
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] out mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555100#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    obtain ⟨saved, held⟩ := input_below host stack mine (by region) saved held stores (by region)
    clear stores
    refine inputItem host cover site saved held (by omega) small ret (by x_side) (by x_fact)
      (by x_fact) ?_ (by x_fact) (by x_fact) ?_
    · simp only [↓readPut]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), narrow_ofNat, BitVec.setWidth_eq]
    intro w g' fin w4 kept df w0 _ _ saved held
    have code' := saved.code .countWitnessSigOps
    x_run code' 159
    exact .done ⟨rfl, rfl, by x_fact, by x_fact, by x_fact, saved, _, _, _, held⟩

end BtcLean.Impl.ISA.X86.Chain
