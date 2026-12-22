import BtcLean.Impl.ISA.X86.EngineMalformedRuntime
import BtcLean.Impl.ISA.X86.EngineMalformedMemory

/-!
  # Memory for the x86-64 tokenizer error path

  The name of the offending opcode comes from the same linked table
  as the token length. The helper calls preserve the constructor,
  parser and tokenizer frames.

  Checked claims:
  * All 256 opcode names and lengths are readable.
  * The installed images supply the complete parser error layout.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine
open RV64 (Span)
open RV64.EngineWitness (Segment old live high separate interval)

set_option maxRecDepth 65536

private theorem executable {a : Word} {n : Nat}
    (ok : 0x400000 ≤ a.toNat ∧ a.toNat + n ≤ 0x800000) :
    UserSpan permissions.executable a n := by
  refine interval (by omega) ?_
  intro x lo hi
  exact ⟨by omega, ok.1.trans lo, hi.trans_le ok.2⟩

private theorem fields (op : UInt8) (off : Word) (field : off = 8 ∨ off = 16) :
    UserSpan permissions.readable (record btcdAMD64OpcodesBase op + off) 8 := by
  have bound := op.toNat_lt
  have low : op.toBitVec.toNat = op.toNat := rfl
  have atRecord : (record btcdAMD64OpcodesBase op).toNat = 0xfaeb20 + op.toNat * 32 := by
    simp only [record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, low]
    change (0xfaeb20 + (op.toNat % 2 ^ 64 * 32) % 2 ^ 64) % 2 ^ 64 = _
    omega
  apply readable
  rcases field with rfl | rfl <;>
    rw [BitVec.toNat_add, atRecord] <;> norm_num <;> omega

private theorem access (op : UInt8) : Next.ErrorAccess permissions (child old) op :=
  ⟨fields op 8 (.inl rfl), fields op 16 (.inr rfl),
    writable (by decide) (by decide), readable (by decide),
    writable (by decide) (by decide), readable (by decide)⟩

private theorem away {a : Word} {n : Nat}
    (ok : 0x9000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4050000) :
    (Next.writes (child old) (child old + 112)).Away a n := by
  exact ⟨separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1)),
    separate (by decide) (by omega) (.inl (le_trans (by decide) ok.1))⟩

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory}
  (caller : WitnessCaller m i count n sig pk images)

include caller

private theorem image (j : Nat) {a : Word} {bytes : Array (BitVec 8)}
    (idx : (SplitFixture.parts i count sig pk images)[j]? = some (.image a bytes))
    (ok : 0x9000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4050000) :
    (Next.writes (child old) (child old + 112)).Image protect m a bytes :=
  ⟨caller.1.mapped idx, below ok.2, away ok⟩

/-- The loaded parser and helpers have readable name fields, executable
text and a protected receiver, frame and return link. -/
theorem errorImage : ErrorImage permissions live protect m old := by
  have data : Permitted (Next.ErrorReadable permissions) amdData := by
    refine ⟨by decide, ?_⟩
    intro x _ hi
    change x.toNat < 0xf499d0 at hi
    change x.toNat < 2 ^ 47 ∧ x.toNat < 0x4070000
    omega
  have layout : Next.ErrorLayout protect (Next.ErrorReadable permissions) m
      (child old) (child old + 112) :=
    ⟨image caller 28 rfl (by decide),
      image caller 12 rfl (by decide),
      image caller 10 rfl (by decide),
      names_amd64 (caller.1.records (i := 38) rfl), below (by decide),
      separate (by decide) (by decide) (by decide), data,
      separate (by decide) (by decide) (by decide), below (by decide),
      below (by decide), separate (by decide) (by decide) (by decide),
      below (by decide), below (by decide), below (by decide),
      below (by decide),
      readable (by decide), below (by decide), away (by decide)⟩
  exact ⟨⟨layout, access, executable (by decide), executable (by decide),
    image caller 23 rfl (by decide), below (by decide)⟩,
    high (by decide) (by decide), high (by decide) (by decide),
    image caller 20 rfl (by decide), below (by decide)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
