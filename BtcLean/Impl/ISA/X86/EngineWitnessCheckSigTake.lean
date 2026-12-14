import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigLoaded
import BtcLean.Impl.ISA.X86.ExecuteCheckSigNext

/-!
  # The x86-64 CHECKSIG calls to the common indexed pop

  Checked claims:
  * At depth two or one, nipN returns the top slice unchanged
    and restores the signature handler's frame through RET.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {target ptr len cap : Word} {d : Nat}

/-- The common 1,400-byte footprint ends just past the saved engine
in the outermost argument space. The nipN link is at offset 288. -/
def checkFrame : Word := dupBase (child old) - 1224

/-- A checked nipN return preserves the CHECKSIG frame and
returns the original slice with a nil error. -/
def CheckTake (d : Nat) (target ptr len cap : Word) (s t : State) : Prop :=
  (∃ last, CheckedTrace permissions s last ∧ firstDecode (parcels last.mem last.pc) 15 =
    some (.ret, 1) ∧ CheckedStep permissions last t) ∧
  t.pc = target ∧ t.regs 4 = checkFrame + 296 ∧ t.regs 5 = checkFrame + 1344 ∧
  t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
  t.mem = nippedWith s.mem checkFrame (window 0) (checkFrame + 1344) d ∧
  t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧ t.regs 7 = 0 ∧ t.regs 6 = 0

/-- The CHECKSIG frame's checked return includes the final RET. -/
theorem CheckTake.trace (h : CheckTake d target ptr len cap v out) :
    CheckedTrace permissions v out :=
  let ⟨_, path, _, step⟩ := h.1
  path.tail step

/-- Both call sites use the same linked code, frame and array.
The depth predecessor selects the slot from the live stack. -/
theorem checkTake
    (code : Loaded live old v.mem btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size))
    (pc : v.pc = btcdAMD64NipNBase) (top : v.regs 4 = checkFrame + 288)
    (base : v.regs 5 = checkFrame + 1344) (g : v.regs 14 = 0x6000)
    (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000)
    (recv : v.regs 0 = window 0 + 288) (idx : v.regs 3 = 0)
    (head : SliceAt v.mem (window 0 + 288) (window 2) (word (d + 1)) 1003) (bound : d ≤ 1)
    (item : SliceAt v.mem (StackPush.slot (window 2) d) ptr len cap)
    (link : readLE v.mem (checkFrame + 288) 8 = target) (user : target.toNat < 2 ^ 47) :
    ∃ out, CheckTake d target ptr len cap v out := by
  have main : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have room : UserSpan permissions.readable (StackPush.slot (window 2) d) 24 := by
    interval_cases d <;> exact readable (by decide)
  have safe : DisjointRead checkFrame 440 (StackPush.slot (window 2) d) 24 := by
    interval_cases d <;> exact separate (by decide) (by decide) (by decide)
  have write : UserSpan permissions.writable checkFrame 440 := writable (by decide) (by decide)
  have apart : DisjointRead checkFrame 440 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have safeCode := missesText write code.2.1
  have start := nipEntryWith (f := v.flags) (fs := v.fsBase) (d := d)
    code.1 code.2.1 safeCode write main.1.2.1 apart top base
    (by rw [g]; exact readable (by decide)) (by rw [g, guard]; decide) recv idx
    (by simpa [BitVec.add_assoc] using head.2.1) (by omega)
  have run := nipWith code.1 code.2.1 safeCode (missesText main.2.1 code.2.1)
    main.1.2.1 main.2.1 room apart safe.flip head item link start
    (fun image frame saved back => leaveNipWith image code.2.1
      (readable (by decide)) frame saved back user)
  rw [← pc] at run
  obtain ⟨last, out, path, ret, step, addr, rsp, bp, thread, rest⟩ := run
  exact ⟨out, ⟨last, path, ret, step⟩, addr, rsp, bp, thread.trans g, rest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
