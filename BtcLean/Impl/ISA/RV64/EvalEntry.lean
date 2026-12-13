import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.Region
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # The RV64 EvalScript activation record

  The guard calls need the original interpreter arguments. This entry
  proof records what stays in registers and what the prologue saves
  in the 1744-byte frame before the first call.

  Checked claims:
  * The stack, guard indirection and saved argument accesses are permitted.
  * The prologue preserves all disjoint reads and reaches the first guard
    with both the link and guard address derived from the linked code.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp : Word}

/-- The entry region ends just after the last initialization check. -/
def part := region coreRV64EvalScript 0 236

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Text.Mapped base part m) (safe : DisjointRead sp 1744 base part.size)
    (frame : Framed m heap sp 1744)
    (run : Text.Mapped base part heap →
      Framed m heap sp 1744 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "save " image:ident safe:ident stack:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current))

variable {guard canary : Word}

/-- Saved return address, callee registers, guard and live arguments
of the base-version EvalScript call. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 1736#64) 8 = r 1 ∧
  readLE m (sp + 1728#64) 8 = r 8 ∧
  readLE m (sp + 1720#64) 8 = r 9 ∧
  readLE m (sp + 1712#64) 8 = r 18 ∧
  readLE m (sp + 1704#64) 8 = r 19 ∧
  readLE m (sp + 1696#64) 8 = r 20 ∧
  readLE m (sp + 1688#64) 8 = r 21 ∧
  readLE m (sp + 1680#64) 8 = r 22 ∧
  readLE m (sp + 1672#64) 8 = r 23 ∧
  readLE m (sp + 1664#64) 8 = r 24 ∧
  readLE m (sp + 1656#64) 8 = r 25 ∧
  readLE m (sp + 1648#64) 8 = r 26 ∧
  readLE m (sp + 1640#64) 8 = r 27 ∧
  readLE m (sp + 1624#64) 8 = canary ∧
  (readLE m (sp + 188#64) 4).truncate 32 = (r 14).truncate 32 ∧
  readLE m (sp + 80#64) 8 = r 15 ∧
  readLE m (sp + 56#64) 8 = r 12 ∧
  readLE m (sp + 88#64) 8 = r 13

/-- Across the guard calls the stack, script and error pointers
stay live. The global and thread pointers are fixed by the ABI. -/
def Live (r : Nat → Word) (sp : Word) (out : Nat → Word) : Prop :=
  out 2 = sp ∧ out 3 = r 3 ∧ out 4 = r 4 ∧ out 9 = r 10 ∧ out 18 = r 11 ∧ out 19 = r 16

set_option maxHeartbeats 2100000 in
-- Check all stores to the save area before the first static guard.
/-- The linked interpreter saves its caller, reads the stack guard and
passes the bnZero guard address to the C++ acquisition helper. -/
theorem start (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 1744 base part.size)
    (write : Span p.writable sp 1744) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 1744)
    (cell : DataAccess p.readable (base + 0x6bba48#64) 8)
    (ptr : readLE m (base + 0x6bba48#64) 8 = guard)
    (cellSafe : DisjointRead sp 1744 (base + 0x6bba48#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 1744 guard 8)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = (base + 0x20f40a) &&& ~~~1 ∧ t.regs 1 = base + 102 ∧
      t.regs 10 = base + 0x6c8178 ∧ Live r sp t.regs ∧
      Framed m t.mem sp 1744 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 1744 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  save mapped safe stack write aligned
  rename_i first f
  refine ⟨cell, ?_⟩
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [f _ _ cellSafe, ptr]
  iterate 2 save mapped safe stack write aligned
  rename_i tmp g
  refine ⟨valid, ?_⟩
  rw [g _ _ guardSafe, value]
  iterate 15 save mapped safe stack write aligned
  rename_i last done
  refine ⟨_, .refl, rfl, rfl, rfl, ⟨BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩, done, ?_⟩
  dsimp only
  simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight,
    readLE_store32, true_and]

end BtcLean.Impl.ISA.RV64.Eval
