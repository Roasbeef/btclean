import BtcLean.Impl.ISA.RV64.Parse.OutputLayout
import BtcLean.Impl.ISA.RV64.Parse.OutputRegs
import BtcLean.Impl.ISA.RV64.Parse.ReadScript
import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # The script of an output in Core on RV64

  Checked claims:
  * `outputScript`: behind the amount, a round of the loop reads the script and
    finishes the record, or throws if the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal k c cap : Nat} {bs rest : List UInt8} {xs : List TxOut} {m heap : Memory}
  {r u : Nat → Word}

/-- What one round of the loop has done. The new record is at `e`. -/
def OutputDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 9 ≤ rest.length ∧
    t.pc = coreRV64ReadOutputsBase + 418#64 ∧ OutputRegs r h n goal t.regs ∧
    ParseHost p lib H cell kind v t.mem ∧ StreamAt p H a b size rest' t.mem ∧
    Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 2 - 4592#64, 4472)]
      (rest.length - rest'.length) heap t.mem ∧
    readLE t.mem (h + 8#64) 8 = e + 40#64 ∧ Made H outputLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := TxOut) rest = none ∧ Thrown t)

variable {e f : Word}

set_option maxRecDepth 65536 in
/-- The end of a round. The bytes of the amount are on the stack, and the stream
is behind them. The memory was `heap` at the start of the round. -/
theorem outputScript (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b h size 4592 24) (spot : RowSpot H r a b h size 4592 40 e heap)
    (stackTaken : H.Owned heap (r 2 - 4592#64) 4592) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size (rest.drop 8) m) (pair : PairAt p H (r 10) a m)
    (step : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 2 - 4592#64, 4472)] 0 heap m)
    (text : Spells (r 2 - 144#64) (rest.take 8) m) (enough : 8 ≤ rest.length)
    (few : rest.length ≤ sizeLimit) (empty : readLE m (e + 36#64) 4 = 0#64)
    (last : readLE m (h + 8#64) 8 = e + 40#64) (left : Room H m scriptRoom)
    (regs : OutputRegs r h n goal u) (u27 : u 27 = e + 40#64) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 402#64, u, m⟩
      (OutputDone p lib H cell kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u20, u21, u22, u26, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨refuse, accept⟩ := output_rest enough text few
  have code' := code .readOutputs
  rv_run code'
  refine leads_pause (known := fun out => Changes [(e, 8)] m out ∧
    readLE out e 8 = readLE m (r 2 - 144#64) 8 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, env⟩ fun m1 ⟨stores, amount, env⟩ => ?_
  have step1 :=
    Since.changes (H := H) stores (by simpa using step.owned (rowTaken.head 8 (by decide)))
  have stack1 := step1.owned (step.owned stackTaken)
  have row1 := step1.owned (step.owned rowTaken)
  have feed1 := feed.since step1 (by simpa using by region) (by simpa using by region)
  have pair1 := pair.since step1 (by simpa using by region)
  have zero : readLE m1 (e + 8#64 + 28#64) 4 = 0#64 := by
    rw [BitVec.add_assoc]
    rv_fact
  have header1 := step1.owned (step.owned headerTaken)
  rv_read (leads_readScript (a := a) (b := b) (o := e + 8#64) (size := size) (bs := rest.drop 8)
    (env := env) (feed := feed1) (pair := by simpa only [↓readPut] using pair1)
    (site := by constructor <;> rv_side)
    (stackTaken := taken_part stack1 (by rv_side)) (taken := taken_part row1 (by rv_side))
    (empty := zero) (room := left.still step1))
    or (fun none _ thrown => .inr ⟨refuse none, thrown⟩)
    with x rest' q m2 found less same step2 feed2 made
  obtain ⟨y, decoded, value, rfl⟩ := accept x rest' found
  have one' : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 2 - 4592#64, 4472)] (0 + 0)
      heap m1 := step.inside step1 (by simpa [Covered] using .inr (.inr (.inl (by region))))
  have both := one'.inside step2 (by
    simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl (by region))),
      .inr (.inr (.inr (by region)))⟩)
  have took := bytes_takes found
  rw [List.length_drop] at took
  have front := step2.copy (taken_part header1 (a := h) (b := h + 8#64) (k := 8) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have head := step2.copy (row1.head 8 (by decide))
    (by simpa using ⟨by region, by region, by region⟩)
  refine .done (.inl ⟨y, rest', decoded, by omega, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, ‹_›, feed2, both.less ?_, by rv_fact, made_output ?_ (made.away fun x own => ?_)⟩)
  · rw [cost, List.length_drop]
    omega
  · rw [← value]
    rv_fact
  · exact step1.used x (step.used x own (by simp [Outside])) (by simp [Outside])

end BtcLean.Impl.ISA.RV64.Parse
