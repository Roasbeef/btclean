import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Held
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Build
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Calls
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Held

/-!
# The witness program in the last push of an input on x86-64

`CountWitnessSigOps` tests if the last push is a witness program.

Checked claims:

* `inputNested`: the last push is not a program, or the function has the count
  of that program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since TempScript inputCost program_rest room_fewer
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (witnessProgram? witnessSigOps)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {g : Flags} {b d : Word} {c spent : Nat} {lock sig data : List UInt8}
  {witness : List (List UInt8)} {flags : Script.Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The test of the last push. -/
theorem inputNested (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (few : spent ≤ 2 * sig.length)
    (short : data.length ≤ sig.length) (at_ : InputPlaced p H fs r data m spent b c d u heap)
    (script : TempScript (user p) H (r 4 - 104#64) data d heap) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 577#64, u, g, heap, fs⟩ fun t =>
      (witnessProgram? data = none ∧ Reached (coreAMD64CountWitnessSigOpsBase + 688#64) fs
        (fun q out => q 4 = r 4 - 184#64 ∧ Forward q ∧
          InputHeld p H fs r m spent [] data 0#64 0 b c d out) t) ∨
      ∃ v program b' c', witnessProgram? data = some (v, program) ∧
        Reached (coreAMD64CountWitnessSigOpsBase + 620#64) fs (fun q out =>
          q 4 = r 4 - 184#64 ∧ Forward q ∧
            q 0 = BitVec.ofNat 64 (witnessSigOps v program witness % 2 ^ 32) ∧
              InputHeld p H fs r m (3 * sig.length + (witness.getLast?.getD []).length) program data
                b' c' b c d out) t := by
  obtain ⟨⟨u4, u3, u5, u14, df⟩, u7, saved, empty, push⟩ := at_
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have limit : data.length < 2 ^ 30 := (short.trans site.sigSmall).trans_lt (by decide)
  have none_ {x : Word} {n : Nat} : Apart (0#64, 0) (x, n) := fun _ hit =>
    absurd hit (Nat.not_lt_zero _)
  have now : InputHeld p H fs r m spent [] data 0#64 0 b c d heap :=
    ⟨saved, ⟨empty, fun x hit => absurd hit (Nat.not_lt_zero _), push.held.since, push.held.same⟩,
      push, script.size.symm ▸ (by x_fact), none_, none_⟩
  have object : Owned (reads p) (writes p) 8 (r 4 - 104#64, 32) := by region
  have away : Apart (r 4 - 4392#64, 4248) (d, data.length) :=
    (push.place.off (by region) (by region)).symm
  have temp := push.place.held object push.held.since script limit
  have mine : H.Owned m (r 4 - 4392#64) 4392 := push.place.taken
  have code' := saved.code .countWitnessSigOps
  clear empty push script saved
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
    readLE mid (r 4 - 192#64) 8 = 8555532#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have slot := Since.changes (H := H) stores
    (by simpa using taken_part (now.held.since.owned mine) (by region))
  have temp := temp.after slot (by simpa using by region) (by simpa using away.mono (by region))
  have now := now.below host stack taken stores (by region)
  clear stores slot code'
  have all := now.held.since.owned taken
  have room : ∃ k, H.room mid (k + data.length) := by
    obtain ⟨k, all⟩ := site.room
    refine ⟨k, now.held.since.room _ (room_fewer (n := lock.length + 3 * sig.length +
      (witness.getLast?.getD []).length - data.length - spent) ?_)⟩
    unfold inputCost at all
    rwa [show k + data.length + spent + (lock.length + 3 * sig.length +
      (witness.getLast?.getD []).length - data.length - spent) =
        k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  refine inputProgram host cover now.saved.code stack all now.held.vector.first temp (by region)
    away room ret (by x_side) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) ?_
  intro q g' out q4 kept df fixed back
  have q3 : q 3 = r 2 := by x_fact
  have q5 : q 5 = r 4 - 168#64 := by x_fact
  clear kept temp ret
  rcases back with ⟨no, q0, changes⟩ | ⟨v, program, b', c', yes, q0, version, vector, fresh, step⟩
  · have now := now.below host stack taken changes (by region)
    have code' := now.saved.code .countWitnessSigOps
    replace now := fun _ : Unit => now
    clear changes fixed
    x_run code' 688
    exact .done (.inl ⟨no, rfl, rfl, by x_fact, by x_fact, now ()⟩)
  · refine .mono ?_ fun _ done => .inr ⟨v, program, b', c', yes, done⟩
    obtain ⟨saved, held, push, size, -, -⟩ := now
    have offBlock := fresh.apart push.held.vector.taken
    have offPlace := fresh.apart (push.place.used push.held.since)
    replace fresh := fresh.since push.held.since
    have saved := saved.gone host fixed step (taken_part all (by region))
      (by simpa [inputRanges] using ⟨by region, by region, by region⟩)
    have push := push.past step fixed (by region)
      (by simpa [inputRanges] using ⟨⟨by region, by region, by region⟩,
        ⟨by region, by region, by region⟩, by region, by region, by region⟩)
    have := step.copy (a := r 4 - 76#64) (n := 4) (taken_part all (by region))
      (by simpa [inputRanges] using ⟨by region, by region, by region⟩)
    have now : InputHeld p H fs r m (spent + data.length) program data b' c' b c d out :=
      ⟨saved, ⟨vector, fresh, push.held.since, push.held.same⟩, push, by x_fact, offBlock, offPlace⟩
    clear held fixed step vector fresh offBlock offPlace this size push all
    have small := (program_rest yes).2.2.1
    have live := host.live (a := r 2) (by have := site.items.header.user.1; region)
    have code' := saved.code .countWitnessSigOps
    clear saved
    replace now := fun _ : Unit => now
    x_run code'
    x_run code'
    rw [ite_eq_right live]
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] out mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555564#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have now := (now ()).below host stack taken stores (by region)
    clear stores
    refine inputItem host cover site now.saved now.held (by omega) small ret (by x_side)
      (by x_fact) (by x_fact) ?_ (by x_fact) (by x_fact) ?_
    · simp only [↓readPut]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), narrow_ofNat, BitVec.setWidth_eq]
    intro w g' fin w4 _ df w0 step fixed _ _
    have now := now.past host taken step fixed (by simpa using by region)
    exact reached ⟨w4, df, w0, { now with
      held := { now.held with since := now.held.since.less (by omega) }
      push := { now.push with held :=
        { now.push.held with since := now.push.held.since.less (by omega) } } }⟩

end BtcLean.Impl.ISA.X86.Chain
