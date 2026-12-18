import BtcLean.Impl.ISA.X86.EvalStrictContents

/-!
  # The checked x86-64 signature encoding return

  The same caller supplies the two signature pointers, saved
  return address and thread guard. All data loads read that
  signature and all successful and failed checks meet at +33.

  Checked claims:
  * The actual checked return has the literal BIP66 value in EAX.
  * On a nonempty push this equals the independent DER rule on the prefix.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- The range branch and the subsequent tests arrive at +33 with
the independent BIP66 Boolean. -/
theorem decideAt (code : Mapped base coreAMD64IsValidSignatureEncoding s.mem)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p s.mem data sig)
    (pc : s.pc = base + if 9 ≤ sig.length ∧ sig.length ≤ 73 then 64 else 33)
    (src : s.regs 7 = data) (size : s.regs 6 = word sig.length) (zero : s.regs 2 = 0) :
    Decision p base s (Der.isValidSignatureEncoding sig) := by
  rw [encoding]
  refine Decision.step .refl pc rfl rfl ⟨rfl, rfl, rfl⟩ zero ?_
  exact fun ok entry => checkContents code ex h entry ok.1 ok.2 src size zero

/-- The strict helper restores the stack and returns the BIP66 bit
through its actual link after storing and checking the caller's guard. -/
theorem predicate (code : Mapped base coreAMD64IsValidSignatureEncoding s.mem)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p s.mem data sig) (room : sig.length ≤ 520) (pc : s.pc = base)
    (top : s.regs 4 = sp + 24) (src : s.regs 7 = data) (last : s.regs 6 = data + word sig.length)
    (read : UserSpan p.readable sp 32) (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (write : UserSpan p.writable (sp + 8) 8)
    (away : DisjointRead (sp + 8) 8 data sig.length)
    (split : DisjointRead (sp + 8) 8 (s.fsBase + 40) 8)
    (valid : (readLE s.mem (sp + 24) 8).toNat < 2 ^ 47) :
    Returns p s (fun t =>
      t.pc = readLE s.mem (sp + 24) 8 ∧
      t.mem = storeLE 8 s.mem (sp + 8) (readLE s.mem (s.fsBase + 40) 8) ∧
      t.fsBase = s.fsBase ∧ t.regs 4 = sp + 32 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 12 = s.regs 12 ∧
      t.regs 0 = if Der.isValidSignatureEncoding sig then 1 else 0) := by
  have run := beginCheck (f := s.flags) code ex top src last room tls write
  rw [show base + (0 : Word) = s.pc by rw [addZero, pc]] at run
  obtain ⟨_, t, path, dest, mem, fs, rsp, bp, saved, z, beginAt, size⟩ := run
  have installed := code.afterStore 8 (readLE s.mem (s.fsBase + 40) 8)
    (Payload.textAway write ex)
  have bytes := h.after (readLE s.mem (s.fsBase + 40) 8) away
  rw [← mem] at installed bytes
  obtain ⟨u, trace, addr, same, thread, keep, bit⟩ :=
    decideAt installed ex bytes dest beginAt size z
  rw [← same] at installed
  have tlsAt := thread.trans fs
  have guard : readLE u.mem (sp + 8) 8 = readLE u.mem (u.fsBase + 40) 8 := by
    rw [tlsAt, same, mem, split.read_store]
    exact BtcLean.Impl.Btcd.RiscV.readLE_store64 _ _ _
  have link : readLE u.mem (sp + 24) 8 = readLE s.mem (sp + 24) 8 := by
    rw [same, mem, DisjointRead.read_field _ sp 8 24 _ 8 8 (by decide)]
  have back := finish (f := u.flags) (Der.isValidSignatureEncoding sig) installed ex
    (keep.1.trans rsp) bit read (tlsAt.symm ▸ tls) guard (by rwa [link])
  rw [← addr] at back
  obtain ⟨v, w, steps, ret, endStep, returned, after, kept, pos, frame, val, result⟩ := back
  exact ⟨v, w, path.trans (trace.trans steps), ret, endStep, returned.trans link,
    after.trans (same.trans mem), kept.trans tlsAt, pos, frame.trans (keep.2.1.trans bp),
    val.trans (keep.2.2.trans saved), result⟩

/-- For a nonempty push the helper decides precisely the DER prefix.
The trailing method byte never changes this result. -/
theorem derPrefix (ne : sig ≠ []) :
    Der.isValidSignatureEncoding sig = Der.isStrict sig.dropLast := by
  rw [← Der.isValidSignatureEncoding_append_singleton sig.dropLast (sig.getLast ne),
    List.dropLast_append_getLast ne]

end BtcLean.Impl.ISA.X86.Eval.Strict
