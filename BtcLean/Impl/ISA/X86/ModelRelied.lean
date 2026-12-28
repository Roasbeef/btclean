import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.EngineWitnessCode
import BtcLean.Impl.ISA.X86.ModelEngine

/-!
  # What a caller of NewEngine relies on in the example on x86-64

  Several example memories extend the first one. They add a witness, a fetcher or a long script
  above the stack, and they change the record of the signed input. The linked program, the tables
  and the fixed words of the runtime stay the same.

  Checked claims:
  * The caller relies on the bytes of the first memory and on the bytes above the stack. They miss
    the arena and all frames.
  * Each memory that agrees with the first one outside the record holds the linked program and the
    tables of the opcodes.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxRead (Spans)
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

/-- What the caller relies on: the bytes of the example, the two fields of the signature cache
and the memory above the stack. -/
def Relied (x : Word) : Prop :=
  live x ∨ 0x790000001000 ≤ x.toNat ∧ x.toNat < 0x790000001010 ∨ 0x7e0000000000 ≤ x.toNat

/-- The memory agrees with the first one below the arguments of the caller for a fetcher, outside
the script and the witness in the record of the signed input. -/
def Based (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) (m : Memory) : Prop :=
  ∀ x : Word, x.toNat < 0x7d00000000d0 → x.toNat < 0x4028 ∨ 0x4058 ≤ x.toNat →
    m x = start body i input sig pk x

variable {body : TxBody} {i n k : Nat} {input : TxIn} {sig pk : List UInt8} {a b x base : Word}
  {text : Array (BitVec 8)} {access : Prop} {m : Memory}

/-- These bytes are in use from the start. -/
theorem relied_busy (h : Relied x) : Busy 0 x := by
  rcases h with old | high
  · exact busy_live old
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- NewEngine keeps the bytes of the example. -/
theorem lasting_relied (h : Lasting live old x) : Lasting Relied old x := ⟨.inl h.1, h.2⟩

/-- NewEngine keeps the bytes above the stack. -/
theorem relied_high (high : 0x7e0000000000 ≤ x.toNat) : Lasting Relied old x := by
  refine ⟨.inr (.inr high), ?_⟩
  have := x.isLt
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
  omega

/-- What NewEngine keeps lies below the arena, in the fields of the signature cache, in the stack
bound or above the stack. -/
theorem relied_place (h : Lasting Relied old x) :
    ((x.toNat < 0x4000000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∨
      0x790000001000 ≤ x.toNat ∧ x.toNat < 0x790000001010 ∨ 0x7e0000000000 ≤ x.toNat) ∧
      ¬arena.Record x := by
  obtain ⟨old' | high, away⟩ := h
  · exact (lasting_low ⟨old', away⟩).imp_left .inl
  refine ⟨.inr high, fun mine => ?_⟩
  have := records mine
  omega

/-- A range of these bytes misses the arena and the stack. -/
theorem relied_apart (alive : Span Relied a n) (away : DisjointRead old 296 a n)
    (high : 0x4000000 ≤ b.toNat) (fits : b.toNat + k ≤ 0x7e0000000000)
    (gap : b.toNat + k ≤ 0x790000001000 ∨ 0x790000001010 ≤ b.toNat := by decide)
    (gap' : b.toNat + k ≤ 0x79fffffffff8 ∨ 0x7a0000000000 ≤ b.toNat := by decide) :
    DisjointRead b k a n := by
  intro j hj
  have := (relied_place ⟨alive.2 j hj, away j hj⟩).1
  rw [BitVec.toNat_sub]
  omega

/-- A read of the common bytes. -/
theorem Based.read (h : Based body i input sig pk m) (few : a.toNat + n ≤ 0x7d00000000d0)
    (away : a.toNat + n ≤ 0x4028 ∨ 0x4058 ≤ a.toNat) :
    readLE m a n = readLE (start body i input sig pk) a n :=
  Spans.keep (P := fun x : Word => x.toNat < 0x7d00000000d0 ∧ (x.toNat < 0x4028 ∨ 0x4058 ≤ x.toNat))
    (fun x at_ => h x at_.1 at_.2) (interval (by omega) fun x lo hi => by omega)

/-- A linked symbol. -/
theorem Based.symbol (h : Based body i input sig pk m)
    (root : Span (fun x => permissions.readable x ∧ Rooted x) base text.size)
    (one : Loaded live old (start body i input sig pk) base text access) :
    Loaded Relied old m base text access :=
  ⟨fun j lt => (h _ (by have := (root.2 j lt).2.2.1; omega)
      (.inr (by have := (root.2 j lt).2.1; omega))).trans (one.1 j lt), one.2.1,
    one.2.2.1.mono fun _ => .inl, one.2.2.2⟩

/-- The tables of the opcodes. -/
theorem Based.tables (h : Based body i input sig pk m) (l : Fits body i input sig pk) :
    LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  obtain ⟨slot, rows⟩ := Model.tables l
  have at_ : btcdAMD64OpcodesBase.toNat < 2 ^ 32 ∧ 0x4058 ≤ btcdAMD64OpcodesBase.toNat ∧
      btcdAMD64SuccessBase.toNat < 2 ^ 32 ∧ 0x4058 ≤ btcdAMD64SuccessBase.toNat := by decide
  refine ⟨(h.read (by decide) (.inr (by decide))).trans slot, fun op => ?_⟩
  obtain ⟨name, width, success⟩ := rows op
  have small := op.toBitVec.isLt
  have row : (Tokenizer.record btcdAMD64OpcodesBase op).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 := by
    simp only [Tokenizer.record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
  have field : (Tokenizer.record btcdAMD64OpcodesBase op + 24).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 + 24 := by
    rw [BitVec.toNat_add, row]
    change (_ + 24) % _ = _
    omega
  have hit : (btcdAMD64SuccessBase + op.toBitVec.zeroExtend 64).toNat =
      btcdAMD64SuccessBase.toNat + op.toBitVec.toNat := by
    rw [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  exact ⟨(h _ (by omega) (.inr (by omega))).trans name,
    (h.read (by omega) (.inr (by omega))).trans width,
    (h _ (by omega) (.inr (by omega))).trans success⟩

/-- No word of the arena is in use at the start. -/
theorem Based.used (h : Based body i input sig pk m) (l : Fits body i input sig pk) :
    arena.used m = 0 := by
  have same : readLE m counter 8 = readLE (start body i input sig pk) counter 8 :=
    h.read (by decide) (.inr (by decide))
  have zero := start_used l
  rw [GoBump.used, show arena.slot = counter from rfl] at zero ⊢
  rw [same]
  exact zero

/-- The stack bound of the goroutine. -/
theorem Based.guard (h : Based body i input sig pk m) : readLE m (thread + 16) 8 = stackLimit :=
  (h.read (by decide) (.inr (by decide))).trans start_guard

end BtcLean.Impl.ISA.X86.Model
