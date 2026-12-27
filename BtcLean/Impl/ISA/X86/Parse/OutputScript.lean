import BtcLean.Impl.ISA.RV64.Parse.OutputLayout
import BtcLean.Impl.ISA.X86.Parse.OutputRegs
import BtcLean.Impl.ISA.X86.Parse.ReadScript
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # The script of an output in Core on x86-64

  A round of the output loop has the amount in a register. It stores the amount
  in the new record and reads the script.

  Checked claims:
  * `outputScript`: the record holds the output that the decoder gives, or the
    function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt bytes_takes cost made_output
  outputLayout output_rest scriptRoom sizeLimit)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e i : Word}
  {size n goal : Nat} {rest : List UInt8} {m heap old : Memory} {r u : Nat → Word} {g : Flags}

/-- What one round of the loop has done. The new record is at `e`. -/
def OutputDone (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 9 ≤ rest.length ∧
    t.pc = coreAMD64ReadOutputsBase + 407#64 ∧ t.fsBase = fs ∧ OutputRegs r h n goal t.regs ∧
    ParseHost p lib H fs kind v t.mem ∧ StreamAt (user p) H a b size rest' t.mem ∧
    Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 4 - 4472#64, 4408)]
      (rest.length - rest'.length) heap t.mem ∧
    readLE t.mem (h + 8#64) 8 = e + 40#64 ∧ Made H outputLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := TxOut) rest = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The end of a round. The stream is behind the amount. The memory was `heap`
at the start of the round. -/
theorem outputScript (env : ParseHost p lib H fs kind v m)
    (site : ReaderSite p r l a b h size 4472 4480 24)
    (spot : RowSpot H r a b h size 4472 4480 40 e heap)
    (stackTaken : H.Owned heap (r 4 - 4472#64) 4480) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size (rest.drop 8) m) (pair : PairAt (user p) H (r 7) a m)
    (step : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 4 - 4472#64, 4408)] 0 heap m)
    (text : Spells i (rest.take 8) old) (enough : 8 ≤ rest.length)
    (few : rest.length ≤ sizeLimit) (empty : readLE m (e + 36#64) 4 = 0#64)
    (last : readLE m (h + 8#64) 8 = e + 40#64) (left : Room H m scriptRoom)
    (regs : OutputRegs r h n goal u) (u6 : u 6 = e + 40#64) (u1 : u 1 = readLE old i 8) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 391#64, u, g, m, fs⟩
      (OutputDone p lib H fs kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨refuse, accept⟩ := output_rest enough text few
  have code' := code .readOutputs
  x_run code'
  refine leads_pause (known := fun out => Changes [(e, 8), (r 4 - 112#64, 8)] m out ∧
    readLE out e 8 = readLE old i 8 ∧
    readLE out (r 4 - 112#64) 8 = 2142535#64 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, env⟩ fun m1 ⟨stores, amount, back, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using ⟨step.owned (rowTaken.head 8 (by decide)),
      step.owned (taken_part stackTaken (by region))⟩)
  have stack1 := step1.owned (step.owned stackTaken)
  have row1 := step1.owned (step.owned rowTaken)
  have feed1 := feed.since step1 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have pair1 := pair.since step1 (by simpa using ⟨by region, by region⟩)
  have zero : readLE m1 (e + 8#64 + 28#64) 4 = 0#64 := by
    rw [BitVec.add_assoc]
    x_fact
  have header1 := step1.owned (step.owned headerTaken)
  x_read (leads_readScript (a := a) (b := b) (o := e + 8#64) (size := size) (bs := rest.drop 8)
    (w := 2142535#64) (env := env) (feed := feed1)
    (pair := by simpa only [↓readPut] using pair1) (site := by constructor <;> x_side)
    (stackTaken := taken_part stack1 (by x_side)) (taken := taken_part row1 (by x_side))
    (empty := zero) (room := left.still step1))
    or (fun none _ thrown => .inr ⟨refuse none, thrown⟩)
    with x rest' q m2 found less same step2 feed2 made
  obtain ⟨y, decoded, value, rfl⟩ := accept x rest' found
  have one' : Since H [] [(a, 32), (h + 8#64, 8), (e, 40), (r 4 - 4472#64, 4408)] (0 + 0)
      heap m1 := step.inside step1 (by
        simpa [Covered] using ⟨.inr (.inr (.inl (by region))), .inr (.inr (.inr (by region)))⟩)
  have both := one'.inside step2 (by
    simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl (by region))),
      .inr (.inr (.inr (by region)))⟩)
  have took := bytes_takes found
  rw [List.length_drop] at took
  have front := step2.copy (taken_part header1 (a := h) (b := h + 8#64) (k := 8) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have head := step2.copy (row1.head 8 (by decide))
    (by simpa using ⟨by region, by region, by region⟩)
  refine .done (.inl ⟨y, rest', decoded, by omega, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact, by x_fact⟩, ‹_›, feed2, both.less ?_, by x_fact,
    made_output ?_ (made.away fun x own => ?_)⟩)
  · rw [cost, List.length_drop]
    omega
  · rw [← value]
    x_fact
  · exact step1.used x (step.used x own (by simp [Outside])) (by simp [Outside])

end BtcLean.Impl.ISA.X86.Parse
