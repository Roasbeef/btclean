import BtcLean.Impl.ISA.X86.EvalSignatureByte
import BtcLean.Impl.ISA.Core.CopyRange

/-!
  # Copying the signature after the canonical header

  The same loop fills both kinds of storage. Its prefix invariant
  records the source bytes as they were before the loop and excludes
  new writes anywhere outside the destination payload.

  Checked claims:
  * The checked loop reaches every prefix of the complete signature.
  * Combining the final copy and the header gives Script.pushEncoding.
  * Eight concrete payloads cover 1, 27, 28, 75, 76, 255, 256 and 520 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- Each prefix of the linked payload loop preserves the source
and writes exactly the corresponding signature bytes in order. -/
theorem copyPayload {k : Nat} (nonempty : 0 < n) (bound : n ≤ 520) (limit : k ≤ n)
    (code : Mapped base coreAMD64BuildSignatureScript s.mem)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (pc : s.pc = base + 176) (src : s.regs 12 = data) (dest : s.regs 5 = atByte)
    (zero : s.regs 0 = 0) (count : s.regs 1 = word n)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable atByte n)
    (apart : DisjointRead atByte n data n) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + (if k = n then 194 else 176) ∧
      t.fsBase = s.fsBase ∧ t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 3 ∧
      t.regs 5 = atByte ∧ t.regs 12 = data ∧ t.regs 0 = word k ∧ t.regs 1 = word n ∧
      Copy.Prefix s.mem t.mem data atByte n k := by
  induction k with
  | zero =>
    rw [ite_eq_right (by omega)]
    exact ⟨s, .refl, pc, rfl, rfl, rfl, dest, src, zero, count, Copy.start⟩
  | succ i ih =>
    obtain ⟨u, path, site, tls, top, obj, dst, first, index, size, copied⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at site
    have loaded := copied.1.mapped (Payload.textAway write ex) code
    obtain ⟨_, t, steps, next, fs, mem, stack, kept, last, lo, idx, len⟩ :=
      payloadByte (f := u.flags) (fs := u.fsBase) loaded ex first dst index size
        read write bound limit
    rw [← site] at steps
    refine ⟨t, path.trans steps, next, fs.trans tls, stack.trans top, kept.trans obj,
      last, lo, idx, len, ?_⟩
    rw [mem]
    exact copied.advance apart (by omega) limit

/-- The actual prefix and newly copied bytes in storage are exactly
the independent CScript encoding, including the hash type byte. -/
theorem encoded {signature : List UInt8} {src stop : Word}
    (bound : signature.length ≤ 520)
    (copied : Copy.Prefix m heap src (data + word (Spend.signatureHeader signature).length)
      signature.length signature.length)
    (head : ScriptRange m data (data + word (Spend.signatureHeader signature).length)
      (Spend.signatureHeader signature))
    (input : ScriptRange m src stop signature)
    (fits : data.toNat + (Script.pushEncoding signature).length < 2 ^ 64) :
    ScriptRange heap data (data + word (Script.pushEncoding signature).length)
      (Script.pushEncoding signature) := by
  have total := Spend.signatureTotal bound
  rw [Spend.signaturePush bound] at fits total ⊢
  exact copied.appendRange head input fits (by omega)

/-- These complete byte vectors retain the final hash-type byte
on both sides of the inline threshold and both opcode boundaries.
At 520 bytes the length field is 08 02 in little-endian order. -/
theorem payloadVectors :
    let sample := fun n => List.replicate n (0x30 : UInt8) ++ [0x81]
    Script.pushEncoding [0x81] = [1, 0x81] ∧
    Script.pushEncoding (sample 26) = 27 :: sample 26 ∧
    Script.pushEncoding (sample 27) = 28 :: sample 27 ∧
    Script.pushEncoding (sample 74) = 75 :: sample 74 ∧
    Script.pushEncoding (sample 75) = 0x4c :: 76 :: sample 75 ∧
    Script.pushEncoding (sample 254) = 0x4c :: 0xff :: sample 254 ∧
    Script.pushEncoding (sample 255) = 0x4d :: 0 :: 1 :: sample 255 ∧
    Script.pushEncoding (sample 519) = 0x4d :: 8 :: 2 :: sample 519 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
