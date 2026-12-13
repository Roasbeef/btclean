import BtcLean.Impl.ISA.X86.EvalVersion
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The x86-64 Script number serializer frame

  The low address is the slot used by the nested CALL. The six
  register saves and the TLS canary lie above the local vector.

  Checked claims:
  * A nonzero integer reaches the first iteration with the argument,
    callee saves and guard in the private 128-byte frame.
  * Positive integers 1 through 16 request one byte from operator new
    at its linked address with the exact return word.
-/

namespace BtcLean.Impl.ISA.X86.Number

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs canary : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped base coreAMD64ScriptNum m)
    (safe : DisjointRead sp 128 base coreAMD64ScriptNum.size)
    (frame : Framed m heap sp 128)
    (run : Mapped base coreAMD64ScriptNum heap →
      Framed m heap sp 128 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "normalizeSp " stack:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$stack:term, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd])

local macro "save " image:ident safe:ident stack:ident write:ident : tactic =>
  `(tactic|
    (normalizeSp $stack
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

/-- Six register saves, the TLS canary and the signed argument. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 120#64) 8 = r 15 ∧ readLE m (sp + 112#64) 8 = r 14 ∧
  readLE m (sp + 104#64) 8 = r 13 ∧ readLE m (sp + 96#64) 8 = r 12 ∧
  readLE m (sp + 88#64) 8 = r 5 ∧ readLE m (sp + 80#64) 8 = r 3 ∧
  readLE m (sp + 64#64) 8 = canary ∧ readLE m (sp + 16#64) 8 = r 6

/-- XMM0 is zero, R12 holds the caller's
destination and the stack pointer addresses the first local word. -/
def Initial (sp vec : Word) (regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 12 = vec ∧ regs 16 = 0 ∧ regs 17 = 0

set_option maxHeartbeats 1500000 in
-- Check six saves and the two local spills.
/-- The nonzero argument reaches the vector initialization with
the register saves and stack canary intact. -/
theorem start (mapped : Mapped base coreAMD64ScriptNum m)
    (safe : DisjointRead sp 128 base coreAMD64ScriptNum.size)
    (write : UserSpan p.writable sp 128)
    (stack : r 4 = sp + 128) (nonzero : r 6 ≠ 0)
    (tls : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 128 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 96 ∧ t.fsBase = fs ∧ Initial sp (r 7) t.regs ∧
      Framed m t.mem sp 128 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 128 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 7 save mapped safe stack write
  rename_i after pushes
  normalizeSp stack
  refine ⟨tls, ?_⟩
  erw [pushes _ _ apart, value]
  save mapped safe stack write
  rename_i current filled
  normalizeSp stack
  rw [ite_eq_left (show (!(r 6 == 0)) = true by simpa using nonzero)]
  have bound : 96 < coreAMD64ScriptNum.size := by decide +kernel
  refine ⟨(ex.2 96 bound).1, _, .refl, rfl, rfl, ?_, filled, ?_⟩
  · simp (config := { decide := true }) only [Initial, put_apply, ↓reduceIte,
      and_true]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight,
      true_and]

/-- At operator new, R12 points to the output vector, RBX and R14 hold
the number, and the old allocation and its size are zero. -/
def Pending (ptr n : Word) (regs : Nat → Word) : Prop :=
  regs 12 = ptr ∧ regs 3 = n ∧ regs 14 = n ∧ regs 13 = 0 ∧ regs 15 = 0

/-- The one-byte allocation target shares the serializer's load bias. -/
theorem new_address (bias : Word) :
    bias + coreAMD64ScriptNumBase + 0x2d63a0 = bias + coreAMD64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

set_option maxHeartbeats 2000000 in
-- Follow the first iteration through the one-byte allocation request.
/-- Every positive Script constant asks for exactly one byte from
operator new. The nested CALL pushes the linked continuation at offset 262. -/
theorem request {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 16) (arg : r 6 = BitVec.ofNat 64 n)
    (mapped : Mapped base coreAMD64ScriptNum m)
    (safe : DisjointRead sp 128 base coreAMD64ScriptNum.size)
    (access : UserSpan p.readable sp 128) (write : UserSpan p.writable sp 128)
    (aligned : sp.toNat % 16 = 8)
    (init : Initial sp (r 7) regs) (saved : Saved m sp canary r)
    (target : (base + 0x2d63a0).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base + 96, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x2d63a0 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = 1 ∧
      readLE t.mem sp 8 = base + 262 ∧ Pending (r 7) (r 6) t.regs ∧
      readLE t.mem (sp + 8#64) 8 = 1 ∧ Framed m t.mem sp 128 ∧
      Saved t.mem sp canary r) := by
  have initial : Framed m m sp 128 := fun _ _ _ => rfl
  obtain ⟨stack, dest, low, high⟩ := init
  have value := saved.2.2.2.2.2.2.2
  x86_block mapped
  normalizeSp stack
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [value]
  have alignedStore : (sp + 40#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
    change (sp.toNat + 40) % 16 = 0
    omega
  refine ⟨alignedStore, ?_⟩
  apply resume mapped safe
  · apply Framed.write
    · decide
    exact Framed.write (by decide) initial
  intro after pair
  x86_block after
  save mapped safe stack write
  rename_i current cleared
  normalizeSp stack
  have neg : decide ((-r 6).toInt < 0) = true := by
    rw [arg]
    interval_cases n <;> decide
  rw [ite_eq_left neg]
  simp (config := { decide := true }) only [true_and, BitVec.add_assoc]
  x86_block current
  normalizeSp stack
  x86_block current
  x86_block current
  save mapped safe stack write
  rename_i sized slots
  x86_block sized
  normalizeSp stack
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [Scan.read_eight]
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, rfl,
    ?_, ?_, ?_, Framed.write (by decide) slots, ?_⟩
  · exact BitVec.add_zero sp
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  · have small : ((r 6).truncate 32).zeroExtend 64 = r 6 := by
      rw [arg]
      interval_cases n <;> decide
    simp (config := { decide := true }) only [Pending, put_apply, ↓reduceIte, dest,
      small, and_true]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field]
    exact saved

end BtcLean.Impl.ISA.X86.Number
