import BtcLean.Impl.ISA.X86.ExecuteEqualNip
import BtcLean.Impl.ISA.X86.EngineWitnessEqualDispatch

/-!
  # The x86-64 comparison caller's two pop sites

  Checked claims:
  * For an occupied slot in this four-item prefix the checked
    nipN call reads the entire slice and returns to the saved
    continuation with the new depth.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)

variable {target ptr cap : Word} {d : Nat}

/-- The common 512-byte footprint ends just past the saved engine
in the outermost argument space. The nipN link is at offset 288. -/
def equalFrame : Word := dupBase (child old) - 336

/-- A checked nipN return preserves the comparison frame and
returns the expected 20-byte slice with a nil error. -/
def EqualTake (d : Nat) (target ptr cap : Word) (s t : State) : Prop :=
  (∃ last, CheckedTrace permissions s last ∧ firstDecode (parcels last.mem last.pc) 15 =
    some (.ret, 1) ∧ CheckedStep permissions last t) ∧
  t.pc = target ∧ t.regs 4 = equalFrame + 296 ∧ t.regs 5 = equalFrame + 400 ∧
  t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
  t.mem = nippedWith s.mem equalFrame (window 0) (equalFrame + 400) d ∧
  t.regs 0 = ptr ∧ t.regs 3 = 20 ∧ t.regs 1 = cap ∧ t.regs 7 = 0 ∧ t.regs 6 = 0

/-- The comparison frame's checked return includes the final RET. -/
theorem EqualTake.trace (h : EqualTake d target ptr cap v out) : CheckedTrace permissions v out :=
  let ⟨_, path, _, step⟩ := h.1
  path.tail step

/-- Both call sites use the same linked code, frame and array.
The depth predecessor selects the slot from the live stack. -/
theorem equalTake
    (code : Loaded live old v.mem btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size))
    (pc : v.pc = btcdAMD64NipNBase) (top : v.regs 4 = equalFrame + 288)
    (base : v.regs 5 = equalFrame + 400) (g : v.regs 14 = 0x6000)
    (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000)
    (recv : v.regs 0 = window 0 + 288) (idx : v.regs 3 = 0)
    (head : SliceAt v.mem (window 0 + 288) (window 2) (word (d + 1)) 1003) (bound : d ≤ 3)
    (item : SliceAt v.mem (StackPush.slot (window 2) d) ptr 20 cap)
    (link : readLE v.mem (equalFrame + 288) 8 = target) (user : target.toNat < 2 ^ 47) :
    ∃ out, EqualTake d target ptr cap v out := by
  have main : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have room : UserSpan permissions.readable (StackPush.slot (window 2) d) 24 := by
    interval_cases d <;> exact readable (by decide)
  have safe : DisjointRead equalFrame 440 (StackPush.slot (window 2) d) 24 := by
    interval_cases d <;> exact separate (by decide) (by decide) (by decide)
  have run := equalNip (f := v.flags) (fs := v.fsBase) code.1 code.2.1
    (writable (by decide) (by decide)) (readable (by decide)) main.1.2.1 main.2.1 room
    (separate (by decide) (by decide) (by decide)) safe top base
    (by rw [g]; exact readable (by decide)) (by rw [g, guard]; decide) recv idx
    head (by omega) item link user
  rw [← pc] at run
  obtain ⟨last, out, path, ret, step, addr, rsp, bp, thread, rest⟩ := run
  exact ⟨out, ⟨last, path, ret, step⟩, addr, rsp, bp, thread.trans g, rest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
