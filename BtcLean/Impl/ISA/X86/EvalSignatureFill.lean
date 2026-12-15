import BtcLean.Impl.ISA.X86.EvalSignatureReturn
import BtcLean.Impl.ISA.X86.OneByte

/-!
  # Both forms of the x86 signature payload write

  The count initially stores the header width, biased by 29 for
  external storage. Adding the payload length does not touch the
  active header. The byte loop writes only after that header.

  Checked claims:
  * The selected destination contains the complete independent encoding.
  * The output field stores the previous physical count plus the payload length.
  * The checked path preserves all other memory and reaches the epilogue.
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

/-- A nonempty signature and a measured header in separate storage
from that source reach the checked epilogue with the full canonical
push and the exact physical count. Only the payload and size change. -/
theorem fillPayload {signature : List UInt8} {src : Word}
    (code : Mapped base coreAMD64BuildSignatureScript s.mem)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (pc : s.pc = base + 150) (obj : s.regs 3 = script)
    (atEnd : s.regs 5 = data + word (Spend.signatureHeader signature).length)
    (lo : s.regs 12 = src) (len : s.regs 14 = word signature.length)
    (hi : s.regs 15 = src + word signature.length)
    (nonempty : 0 < signature.length) (bound : signature.length ≤ 520)
    (size : readLE s.mem (script + 28) 4 = word h) (small : h ≤ 32)
    (head : ScriptRange s.mem data (data + word (Spend.signatureHeader signature).length)
      (Spend.signatureHeader signature))
    (input : ScriptRange s.mem src (src + word signature.length) signature)
    (fits : data.toNat + (Script.pushEncoding signature).length < 2 ^ 64)
    (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable (script + 28) 4)
    (source : UserSpan p.readable src signature.length)
    (dest : UserSpan p.writable (s.regs 5) signature.length)
    (headerGap : DisjointRead (script + 28) 4 data (Spend.signatureHeader signature).length)
    (inputGap : DisjointRead (script + 28) 4 src signature.length)
    (sizeGap : DisjointRead (s.regs 5) signature.length (script + 28) 4)
    (apart : DisjointRead (s.regs 5) signature.length src signature.length) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 194 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 ∧ t.regs 3 = script ∧
      readLE t.mem (script + 28) 4 = word (h + signature.length) ∧
      ScriptRange t.mem data (data + word (Script.pushEncoding signature).length)
        (Script.pushEncoding signature) ∧
      ∀ a k, DisjointRead (script + 28) 4 a k →
        DisjointRead (s.regs 5) signature.length a k → readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨_, u, steps, next, fs, mem, rsp, object, addr, first, zero, count⟩ :=
    countPayload (fs := s.fsBase) (f := s.flags) code ex obj lo len hi nonempty bound
      size read write
  rw [← pc] at steps
  have frame : Scan.Framed s.mem u.mem (script + 28) 4 := by
    intro a k gap
    rw [mem, gap.read_store]
  obtain ⟨t, path, last, tls, sp', dst, _, _, _, _, copied⟩ :=
    copyPayload nonempty bound (Nat.le_refl _)
      (frame.mapped (Payload.textAway write ex) code) ex next first addr zero count
      source dest apart
  rw [ite_eq_left rfl] at last
  have run : CheckedTrace p s u := steps
  refine ⟨t, run.trans path, last, tls.trans fs, sp'.trans rsp, dst.trans object, ?_, ?_, ?_⟩
  · rw [copied.1 _ _ sizeGap, mem, ← Next.readFour, Btcd.RiscV.readLE_store32]
    exact (Spend.signatureWord (by omega)).1
  · rw [atEnd] at copied
    exact encoded bound copied (head.after (fun _ hit => frame.byte headerGap hit))
      (input.after (fun _ hit => frame.byte inputGap hit)) fits
  exact fun a k field payload => (copied.1 a k payload).trans (frame a k field)

end BtcLean.Impl.ISA.X86.Eval.Signature
