import BtcLean.Impl.ISA.RV64.Parse.HeadRegs

/-!
  # The start of Core's block reader on RV64

  Checked claims:
  * `headStart`: the function saves its registers and reads the position of the
    stream.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word}

/-- The registers when the function is ready to read the version. -/
def HeadReady (r : Nat → Word) (cell a : Word) (m : Memory) (u : Nat → Word) : Prop :=
  u 2 = r 2 - 144#64 ∧ u 11 = r 11 ∧ u 12 = a ∧ u 15 = readLE m (a + 24#64) 8 ∧ u 18 = cell ∧
    Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The code in front of the version. -/
theorem headStart (env : ParseHost p lib H cell kind v m) (site : BlockSite p r a b size)
    (owns : BlockOwns H r a b size m) (feed : StreamAt p H a b size bs m) (r12 : r 12 = a) :
    Leads p lib ⟨coreRV64ReadBlockBase, r, m⟩ fun t => t.pc = coreRV64ReadBlockBase + 118#64 ∧
      HeadReady r cell a t.mem t.regs ∧
      HeadMid p lib H cell kind v r m a b size bs 0 t.mem := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨_, value⟩ := known
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have code' := code .readBlock
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => by omega
  refine leads_pause (known := fun out => BlockFrame r v out ∧
    Changes [(r 2 - 5264#64, 5264)] m out ∧ readLE out (r 2 - 120#64) 8 = r 10 ∧
    readLE out (r 2 - 112#64) 8 = r 12 ∧ readLE out (a + 24#64) 8 = BitVec.ofNat 64 pos ∧
    ParseHost p lib H cell kind v out)
    ⟨by constructor <;> rv_fact, by region, by rv_fact, by rv_fact, by rv_fact, env⟩
    fun m1 ⟨frame, changes, first, second, next, env⟩ => ?_
  have step := Since.changes (H := H) changes (by simpa using owns.stack)
  have low := step.owned owns.stack
  refine .done ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by dsimp only; rv_keeps⟩, env, frame,
    feed.since step (by simpa using one) (by simpa using two),
    ⟨by region, taken_part low (by region), ?_⟩, first, step.parts (by simp [Part.refl]), .nil,
    Nat.zero_le _⟩
  rw [show r 2 - 120#64 + 8#64 = r 2 - 112#64 by bv_omega, second, r12]

end BtcLean.Impl.ISA.RV64.Parse
