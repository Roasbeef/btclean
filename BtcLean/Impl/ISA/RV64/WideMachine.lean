import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.RV64.WideInstruction

/-!
  # Steps of the RV64 machine with the added instructions

  A step of the wide machine is a checked step of the first machine or a
  checked step of one of the added instructions. Both act on the same state,
  so a run of the first machine is a run of the wide one.

  Division follows the RISC-V rules for a zero divisor and for overflow. An
  atomic addition runs on one hart without interference.

  LR.W puts the address of its reservation into register slot 64 and sets slot
  65. SC.W has a step only while the reservation for its address is there. Then
  it stores and clears slot 65. A real hart may fail this SC.W without a
  reason, and the model leaves that case out. The Go compiler emits the two
  instructions only in a short loop without other memory accesses. Such a loop
  starts again after a failure, and the RISC-V specification guarantees that it
  ends.

  Checked claims:
  * Every run of the first machine is a run of the wide machine.
  * A run leaves every byte outside the writable region unchanged. `Frozen`
    names this relation between two memories.
  * Division by zero gives all ones and the remainder is the dividend. The one
    signed overflow gives the dividend and a zero remainder.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE reg put Text.Mapped)

/-- The low half of a word, extended by its sign. -/
abbrev low (w : Word) : Word := (w.truncate 32).signExtend 64

/-- The register slot of a floating-point register. -/
abbrev double (i : Nat) : Nat := 32 + i

/-- A quotient by zero has all bits set. -/
def quotient {n : Nat} (signed : Bool) (x y : BitVec n) : BitVec n :=
  if y = 0 then BitVec.allOnes n else if signed then x.sdiv y else x.udiv y

/-- A remainder by zero is the dividend. -/
def remainder {n : Nat} (signed : Bool) (x y : BitVec n) : BitVec n :=
  if y = 0 then x else if signed then x.srem y else x.umod y

/-- The quotient of two doubles, rounded to the nearest double. No proof uses its value. -/
def ratio (x y : Word) : Word :=
  ((Float.ofBits ⟨x⟩) / (Float.ofBits ⟨y⟩)).toBits.toBitVec

/-- A signed integer as a double. No proof uses its value. -/
def toDouble (x : Word) : Word := (Float.ofInt x.toInt).toBits.toBitVec

/-- Execute one added instruction of `width` bytes. A single fills the upper half of its
register with ones. -/
def execute (op : Extra) (width : Nat) (s : State) : State :=
  let next := s.pc + BitVec.ofNat 64 width
  let r := reg s.regs
  let set := fun i v => { s with pc := next, regs := put s.regs i v }
  let half := fun i => (r i).truncate 32
  match op with
  | .mulh d a b =>
    set d ((((r a).signExtend 128 * (r b).signExtend 128) >>> 64).truncate 64)
  | .slti d a v => set d (if (r a).toInt < v.toInt then 1 else 0)
  | .sllw d a b => set d ((half a <<< ((r b) &&& 31).toNat).signExtend 64)
  | .srlw d a b => set d ((half a >>> ((r b) &&& 31).toNat).signExtend 64)
  | .sraw d a b => set d (((half a).sshiftRight ((r b) &&& 31).toNat).signExtend 64)
  | .div d a b => set d (quotient true (r a) (r b))
  | .divu d a b => set d (quotient false (r a) (r b))
  | .rem d a b => set d (remainder true (r a) (r b))
  | .remu d a b => set d (remainder false (r a) (r b))
  | .divw d a b => set d ((quotient true (half a) (half b)).signExtend 64)
  | .divuw d a b => set d ((quotient false (half a) (half b)).signExtend 64)
  | .remw d a b => set d ((remainder true (half a) (half b)).signExtend 64)
  | .remuw d a b => set d ((remainder false (half a) (half b)).signExtend 64)
  | .amoaddw d a b =>
    let old := low (readLE s.mem (r a) 4)
    { s with
      pc := next, regs := put s.regs d old, mem := storeLE 4 s.mem (r a) (old + r b) }
  | .lrw d a =>
    { s with
      pc := next, regs := put (put (put s.regs d (low (readLE s.mem (r a) 4))) 64 (r a)) 65 1 }
  | .scw d a b =>
    { s with
      pc := next, regs := put (put s.regs d 0) 65 0, mem := storeLE 4 s.mem (r a) (r b) }
  | .fld d a v =>
    { s with pc := next, regs := put s.regs (double d) (readLE s.mem (r a + v) 8) }
  | .fsd a b v =>
    { s with pc := next, mem := storeLE 8 s.mem (r a + v) (s.regs (double b)) }
  | .flw d a v =>
    { s with
      pc := next
      regs := put s.regs (double d) (readLE s.mem (r a + v) 4 ||| 0xffffffff00000000) }
  | .fsw a b v =>
    { s with pc := next, mem := storeLE 4 s.mem (r a + v) (s.regs (double b)) }
  | .fdivd d a b =>
    { s with
      pc := next, regs := put s.regs (double d) (ratio (s.regs (double a)) (s.regs (double b))) }
  | .fcvtdl d a =>
    { s with pc := next, regs := put s.regs (double d) (toDouble (r a)) }
  | .fmvxd d a => set d (s.regs (double a))

/-- The special cases of division on 32-bit operands. -/
theorem division_edges :
    quotient true (7 : BitVec 32) 0 = -1 ∧ quotient false (7 : BitVec 32) 0 = 0xffffffff ∧
    remainder true (-7 : BitVec 32) 0 = -7 ∧ remainder false (7 : BitVec 32) 0 = 7 ∧
    quotient true (0x80000000 : BitVec 32) (-1) = 0x80000000 ∧
    remainder true (0x80000000 : BitVec 32) (-1) = 0 ∧
    quotient true (-7 : BitVec 32) 2 = -3 ∧ remainder true (-7 : BitVec 32) 2 = -1 := by decide

/-- The memory operands of an added instruction are permitted and aligned. SC.W
also needs the reservation of LR.W for the same address. -/
def Allowed (p : Permissions) (regs : Nat → Word) : Extra → Prop
  | .amoaddw _ a _ => DataAccess p.readable (reg regs a) 4 ∧ DataAccess p.writable (reg regs a) 4
  | .lrw _ a => DataAccess p.readable (reg regs a) 4
  | .scw _ a _ => regs 65 = 1 ∧ regs 64 = reg regs a ∧ DataAccess p.writable (reg regs a) 4
  | .fld _ a v => DataAccess p.readable (reg regs a + v) 8
  | .fsd a _ v => DataAccess p.writable (reg regs a + v) 8
  | .flw _ a v => DataAccess p.readable (reg regs a + v) 4
  | .fsw a _ v => DataAccess p.writable (reg regs a + v) 4
  | _ => True

/-- Fetch an added instruction from memory. -/
def fetch (s : State) : Option (Extra × Nat) :=
  let h := (readLE s.mem s.pc 2).toNat
  if h % 4 = 3 then (decode32 (readLE s.mem s.pc 4).toNat).map (·, 4)
  else (decode16 h).map (·, 2)

/-- A checked step of one added instruction. -/
def ExtraStep (p : Permissions) (s t : State) : Prop :=
  s.pc.toNat % 2 = 0 ∧ ∃ op n, fetch s = some (op, n) ∧
    Span p.executable s.pc n ∧ Allowed p s.regs op ∧ execute op n s = t

/-- A checked step of the wide machine. -/
def Step (p : Permissions) (s t : State) : Prop := CheckedStep p s t ∨ ExtraStep p s t

/-- A finite run of the wide machine. -/
abbrev Trace (p : Permissions) := Relation.ReflTransGen (Step p)

/-- The two memories agree on every byte that the program may not write. -/
def Frozen (p : Permissions) (m heap : Memory) : Prop := ∀ x, ¬p.writable x → heap x = m x

variable {p : Permissions} {s t : State} {x : Word} {m heap out : Memory}

/-- Unchanged memory is frozen. -/
theorem Frozen.refl : Frozen p m m := fun _ _ => rfl

/-- Consecutive runs keep the same bytes. -/
theorem Frozen.trans (h : Frozen p m heap) (k : Frozen p heap out) : Frozen p m out :=
  fun x no => (k x no).trans (h x no)

/-- Executable code stays mapped. -/
theorem Frozen.mapped (h : Frozen p m heap) {base : Word} {code : Array (BitVec 8)}
    (image : Text.Mapped base code m) (ex : Span p.executable base code.size) :
    Text.Mapped base code heap := fun i lt =>
  (h _ (p.protectedCode _ (ex.2 i lt))).trans (image i lt)

/-- A run of the first machine is a run of the wide machine. -/
theorem Trace.of (h : CheckedTrace p s t) : Trace p s t :=
  Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ h

/-- An allowed added instruction preserves every byte that is not writable. -/
theorem Allowed.frame {op : Extra} (n : Nat) (h : Allowed p s.regs op) (out : ¬p.writable x) :
    (execute op n s).mem x = s.mem x := by
  cases op
  case amoaddw => exact h.2.2.store_outside out _ _
  case scw => exact h.2.2.2.store_outside out _ _
  case fsd => exact h.2.store_outside out _ _
  case fsw => exact h.2.store_outside out _ _
  all_goals rfl

/-- A step preserves every byte that is not writable. -/
theorem Step.frame (h : Step p s t) (out : ¬p.writable x) : t.mem x = s.mem x := by
  rcases h with h | ⟨_, op, n, _, _, ok, rfl⟩
  · exact CheckedTrace.frame (.single h) out
  · exact ok.frame n out

/-- A run preserves every byte that is not writable. -/
theorem Trace.frame (h : Trace p s t) (out : ¬p.writable x) : t.mem x = s.mem x := by
  induction h with
  | refl => rfl
  | tail _ last ih => exact (last.frame out).trans ih

/-- So the memory of a run is frozen. -/
theorem Trace.frozen (h : Trace p s t) : Frozen p s.mem t.mem := fun _ => h.frame

end BtcLean.Impl.ISA.RV64.Wide
