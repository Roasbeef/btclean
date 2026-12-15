import BtcLean.Impl.ISA.X86.ExecuteFindEmit
import BtcLean.Impl.ISA.X86.EngineWitnessFindAdvance

/-!
  # The x86-64 deletion loop's bounded runtime transfer

  Checked claims:
  * A move is possible only at a linked runtime.memmove with one
    of two saved return words and two in-bounds slices.
  * The modeled response copies every requested byte and preserves
    disjoint reads. All other advances must be checked steps.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The only admitted external effect is an exact byte move from
the original script into the separate 25-byte output allocation.
The reply reads the caller link and restores the Go stack. -/
structure FindMove (s t : State) : Prop where
  /-- The measured callee has been reached. -/
  pc : s.pc = btcdAMD64MemmoveBase
  /-- The callee bytes remain mapped with execute permission. -/
  code : Loaded live old s.mem btcdAMD64MemmoveBase btcdAMD64Memmove
    (UserSpan permissions.executable btcdAMD64MemmoveBase btcdAMD64Memmove.size)
  /-- The caller stack and goroutine determine this frame. -/
  caller : s.regs 4 = findSP ∧ s.regs 14 = 0x6000
  /-- Both possible calls have a readable linked return word. -/
  site : UserSpan permissions.readable (s.regs 4) 8 ∧
    (readLE s.mem (s.regs 4) 8 = btcdAMD64FindAndDeleteBase + 315 ∨
     readLE s.mem (s.regs 4) 8 = btcdAMD64FindAndDeleteBase + 703)
  /-- The measured source and destination stay in the respective arrays. -/
  spans : ∃ src dst : Nat, src + (s.regs 1).toNat ≤ 25 ∧ dst + (s.regs 1).toNat ≤ 25 ∧
    s.regs 3 = 0x9000 + word src ∧ s.regs 0 = deletedPtr + word dst
  /-- The source is readable and the destination writable. -/
  access : UserSpan permissions.readable (s.regs 3) (s.regs 1).toNat ∧
    UserSpan permissions.writable (s.regs 0) (s.regs 1).toNat
  /-- The modeled runtime copies the caller's measured interval. -/
  reply : t = resume s 0xdead (LegacyBuffer.move s.mem (s.regs 0) (s.regs 3) (s.regs 1))

/-- Each step is a checked instruction or a bounded runtime move. -/
abbrev FindTrace := Relation.ReflTransGen (fun s t => CheckedStep permissions s t ∨ FindMove s t)

/-- A checked path also admits this more specific service relation. -/
theorem FindTrace.checked (path : CheckedTrace permissions s t) : FindTrace s t := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.inl step)

/-- Only the destination changes, with each new byte coming from
the original source at the same index. -/
theorem FindMove.effect (move : FindMove s t) :
    Framed s.mem t.mem (s.regs 0) (s.regs 1).toNat ∧
    ∀ i, i < (s.regs 1).toNat →
      t.mem (s.regs 0 + word i) = s.mem (s.regs 3 + word i) := by
  rw [move.reply]
  exact ⟨LegacyBuffer.move_frame _ _ _ _, fun i hi => LegacyBuffer.move_byte i hi⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
