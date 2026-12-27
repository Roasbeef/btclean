import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.ByteLibrary
import BtcLean.Impl.ISA.X86.CoreShaLibrary

/-!
  # The calls of the SHA-256 hasher in Core on x86-64

  Core hashes a message piece by piece with an object of 104 bytes. The
  functions `CSHA256::CSHA256`, `Write`, `Finalize` and `Reset` stay outside
  the proof. Their contract is the one that the proofs of the script checks
  use. A function may use 4 KiB below the return address.

  Checked claims:
  * `leads_hasher`, `leads_hasherReset`: the object holds the empty message.
  * `leads_hasherWrite`: the bytes at RSI come after the message.
  * `leads_hasherFinalize`: the digest of the message is at RSI.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spells)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Sha (Buffered)
open CoreSha (Service Entry)
open Wide

/-- The linked code of each service of the hasher. -/
def hasherImage (k : Service) : CodeImage := ⟨k.base, k.code⟩

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {n al : Nat} {bytes input : List UInt8}

/-- The places of a call: the return address, the stack for the called
function and the hasher RDI. -/
structure HasherSite (p : Permissions) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack for the called function. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104)
  /-- The place of the return address. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The object. -/
  object : Owned (reads p) (writes p) 8 (r 7, 104)
  /-- It is not on the stack of the called function. -/
  gap : Apart (r 4 - 4096#64, 4104) (r 7, 104)

private theorem entry (site : HasherSite p r m) (code : Linked p hasherImage m) (k : Service) :
    Entry p ⟨k.base, r, f, m, fs⟩ k := by
  obtain ⟨link, df, stack, top, object, gap⟩ := site
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨rfl, code k, ?_, ⟨top.read, link⟩, df, ⟨low.read, low.write⟩, object.read,
    object.write, gap.reads⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- The constructor. -/
theorem leads_hasher (cover : lib.Covers (CoreSha.library p)) (code : Linked p hasherImage m)
    (site : HasherSite p r m) :
    Leads p lib ⟨Service.construct.base, r, f, m, fs⟩
      (Returned saved ⟨Service.construct.base, r, f, m, fs⟩
        [(r 4 - 4096#64, 4096), (r 7, 104)] fun _ heap => Buffered heap (r 7) []) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.construct.base, r, f, m, fs⟩
    ⟨.construct, entry site code _, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .construct rfl
  exact .of back changes effect

/-- `Reset`. -/
theorem leads_hasherReset (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r m) :
    Leads p lib ⟨Service.reset.base, r, f, m, fs⟩
      (Returned saved ⟨Service.reset.base, r, f, m, fs⟩
        [(r 4 - 4096#64, 4096), (r 7, 104)] fun q heap =>
          Buffered heap (r 7) [] ∧ q 0 = r 7) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.reset.base, r, f, m, fs⟩
    ⟨.reset, entry site code _, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .reset rfl
  exact .of back changes effect

/-- `Write` appends the bytes at RSI. -/
theorem leads_hasherWrite (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r m) (prior : Buffered m (r 7) bytes)
    (text : Spells (r 6) input m) (length : input.length = n) (size : r 2 = BitVec.ofNat 64 n)
    (small : bytes.length + n < 2 ^ 64) (src : Shown (reads p) al (r 6, n))
    (one : Apart (r 4 - 4096#64, 4104) (r 6, n)) (two : Apart (r 7, 104) (r 6, n)) :
    Leads p lib ⟨Service.write.base, r, f, m, fs⟩
      (Returned saved ⟨Service.write.base, r, f, m, fs⟩
        [(r 4 - 4096#64, 4096), (r 7, 104)] fun q heap =>
          Buffered heap (r 7) (bytes ++ input) ∧ q 0 = r 7) := by
  have count : (r 2).toNat = n := by rw [size, toNat_small (by omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.write.base, r, f, m, fs⟩
    ⟨.write, entry site code _, by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [CoreSha.Below, count]
      · exact src.read
      · exact two.reads
      · exact one.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, absorbed, same⟩ := all .write rfl
  refine .of back changes ⟨?_, same⟩
  have reads := ShaReply.reads (size.trans (by rw [length])) (by omega) text
  have := absorbed bytes prior
  simp only [reads] at this
  exact this (by omega)

/-- `Finalize` stores the digest at RSI. The hasher must be reset before the
next message. -/
theorem leads_hasherFinalize (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r m) (prior : Buffered m (r 7) bytes)
    (dst : Owned (reads p) (writes p) al (r 6, 32))
    (one : Apart (r 4 - 4096#64, 4104) (r 6, 32)) (two : Apart (r 7, 104) (r 6, 32)) :
    Leads p lib ⟨Service.finalize.base, r, f, m, fs⟩
      (Returned saved ⟨Service.finalize.base, r, f, m, fs⟩
        [(r 4 - 4096#64, 4096), (r 7, 104), (r 6, 32)] fun _ heap =>
          Spells (r 6) (Sha256.sha256 bytes) heap) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.finalize.base, r, f, m, fs⟩
    ⟨.finalize, entry site code _, dst.write, two.reads, one.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .finalize rfl
  refine .of back changes fun i lt => ?_
  have digest := congrArg (·[i]?) (effect bytes prior)
  have fit : i < (32 : Word).toNat := by rwa [Sha256.sha256_length] at lt
  rw [ShaReply.argument, List.getElem?_ofFn, dite_eq_left fit,
    List.getElem?_eq_getElem lt] at digest
  exact congrArg UInt8.toBitVec (Option.some.inj digest)

end BtcLean.Impl.ISA.X86.Chain
