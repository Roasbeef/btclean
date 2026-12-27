import BtcLean.Impl.ISA.X86.SchnorrCheck
import BtcLean.Impl.ISA.X86.SigCacheDispatch

/-!
  # CheckSignature of btcd on x86-64 with a signature cache, for BIP340

  The Taproot verifier describes its Schnorr check in a record whose signature
  for the cache is the whole witness signature, with or without its hash type
  byte. The verifier parses the key and the signature first, so the key has 32
  bytes and the signature is the first 64 bytes of the one for the cache. A hit
  of the cache then stands for this check.

  Checked claims:
  * The frame of a function, seen from above its return address, is the frame
    of a caller that keeps no slots.
  * Every run of CheckSignature with a cache that finds only checks that pass,
    or without a cache, returns the BIP340 verdict.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The frame of a function with at least 8 bytes above its stack pointer is,
from the word above its return address, a frame without slots that reaches 8
bytes deeper. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.up {p : Permissions} {H : GoHeap} {sp g : Word}
    {d top : Nat} {I : Word → Prop} {start m : Memory} (user : Canonical p)
    (f : GoFrame p H ⟨sp, d, top⟩ g I start m) (le : 8 ≤ top) :
    GoFrame p H ⟨sp + 8, d + 8, 0⟩ g I start m := by
  have span := f.held.write.1
  have floor := f.held.deep
  have bound := f.bound
  dsimp only at span floor bound
  have below : (sp - word d).toNat = sp.toNat - d := StackArea.below_nat (by omega)
  have low : sp.toNat < 2 ^ 47 := by
    have w := f.held.write.2 d (by dsimp only; omega)
    rw [show sp - word d + BitVec.ofNat 64 d = sp from BitVec.sub_add_cancel _ _] at w
    exact user sp (.inr (.inl w))
  have high : (sp + 8).toNat = sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 8) % 2 ^ 64 = _
    omega
  have base : sp + 8 - word (d + 8) = sp - word d := by
    rw [word, word, BitVec.ofNat_add]
    bv_omega
  have off {x : Word} (away : StackArea.Off ⟨sp, d, top⟩ x) :
      StackArea.Off ⟨sp + 8, d + 8, 0⟩ x := by
    unfold StackArea.Off at away ⊢
    dsimp only at away ⊢
    rw [base]
    omega
  refine ⟨⟨by dsimp only; omega, ?_, ?_, fun x mine => off (f.held.records x mine)⟩, ?_, ⟨?_, ?_⟩,
    f.guard, by dsimp only; omega, f.mark, fun x mine => off (f.off x mine), f.same,
    fun x mine => ?_⟩
  · dsimp only
    rw [base]
    exact ⟨by omega, fun i hi => f.held.write.2 i (by dsimp only; omega)⟩
  · dsimp only
    rw [base]
    exact ⟨by have := f.held.read.1; dsimp only at this; omega,
      fun i hi => f.held.read.2 i (by dsimp only; omega)⟩
  · have := f.aligned
    dsimp only at this ⊢
    omega
  · exact ⟨by dsimp only; omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro x low lt
    dsimp only at lt
    rw [high] at lt
    by_cases deep : x.toNat < sp.toNat
    · exact f.used.whole x low deep
    have at_ : x = sp + word (x.toNat - sp.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    rw [at_]
    exact (f.used.area.2 _ (by dsimp only; omega)).live
  have safe := f.safe x mine
  have away := f.off x mine
  unfold StackArea.Off at away
  dsimp only at away
  refine ⟨safe.live, safe.user, ?_⟩
  rcases safe.high with low | above
  · exact .inl low
  refine .inr ?_
  rw [BitVec.toNat_sub, below] at away
  dsimp only at above ⊢
  omega

/-- The low byte of a word whose bits above the first eight are masked off. -/
private theorem low_mask {x : Word} {b : Bool} (h : x &&& 0xff = if b then 1 else 0) :
    x.truncate 8 = if b then 1 else 0 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> bv_decide

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start : Memory}
  {key sig hash : List UInt8}

/-- The record of a Schnorr check, its bytes as at the start, and the cached
answer of the type assertion. -/
def Described (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (a : Word)
    (key sig hash : List UInt8) (m : Memory) : Prop :=
  Taproot.SchnorrRecord (fun x => p.readable x ∧ I x) m a key sig hash ∧ writerAssert.Cached p H m ∧
    ∀ x, I x → m x = start x

/-- verifySigCheck, entered with a Schnorr record, returns the BIP340 verdict
and writes only its return address and argument slot, apart from the runtime. -/
theorem verifies {e most fee dv : Nat} {a : Word} {t : State} (user : Canonical p)
    (calls : SchnorrCalls p lib H e most fee)
    (code : Linked p I start (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (verify : Linked p I start (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify))
    (deep : e + 88 ≤ dv) (short : key.length ≤ most ∧ sig.length ≤ most)
    (digest : hash.length = 32) (full : key.length = 32 → readLE start (a + 8) 8 ≠ 0)
    (enter : GoEnter p H dv 16 btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck I start t)
    (at0 : t.regs 0 = a) (described : Described p H I start a key sig hash t.mem)
    (room : fee ≤ H.room t.mem) :
    Served p lib (fun w => Back t w ∧
      (w.regs 0).truncate 8 = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0) ∧
      GoEffect p writerAssert H (t.regs 4) [(t.regs 4, 16)] fee t.mem w.mem) t := by
  obtain ⟨record, cached, same⟩ := described
  have frame := (enter.frame.up user (by decide)).rebase
  have now {x : Word × Array (BitVec 8)} (h : Linked p I start x) : Linked p I t.mem x :=
    ⟨h.1, h.2.1, h.now enter.frame⟩
  have call : Calls btcdAMD64VerifySigCheckBase (readLE t.mem (t.regs 4) 8) (t.regs 4 + 8)
      (t.regs 14) t :=
    ⟨by rw [BitVec.add_sub_cancel]; exact enter.run, by rw [BitVec.add_sub_cancel],
      enter.canonical⟩
  have low : (t.regs 4).toNat < 2 ^ 47 := by
    have w := (enter.frame.held.base enter.frame.held.write).2 0 (by dsimp only; decide)
    rw [BitVec.add_zero] at w
    exact user _ (.inr (.inl w))
  refine (Taproot.kindRun (D := dv + 8) user (now code) (now verify) calls frame cached (by omega)
    call (by rw [at0]; exact record) short digest (by
      rw [at0]
      exact fun size => (Taproot.read_kept (fun x h => same x h.2)
        (record.span.field 8 8 (by decide))).trans_ne (full size)) room).bind
    fun w ⟨run, bit, effect⟩ => .done ⟨run, low_mask bit, { effect with
      kept := fun x safe off => effect.kept x ⟨safe.live, safe.user, ?_⟩ fun _ no => by cases no }⟩
  have gap := off _ (.head _)
  dsimp only at gap
  rcases safe.high with below | above
  · exact .inl below
  refine .inr ?_
  rw [BitVec.toNat_sub_of_le above] at gap
  rw [BitVec.toNat_add]
  change (_ + 8) % 2 ^ 64 ≤ _
  omega

/-- The masked low byte of a word that holds a Go bool. -/
private theorem mask_low {x : Word} {b : Bool} (h : x.truncate 8 = if b then 1 else 0) :
    x &&& 0xff = if b then 1 else 0 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> bv_decide

open BtcLean.Impl.ISA.Taproot (SchnorrRecord) in
open BtcLean.Impl.ISA.X86.Taproot (Judged) in
/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the BIP340 verdict for a Schnorr check. The record also holds the
signature for the cache, whose first 64 bytes are the signature, and the key
has 32 bytes. -/
theorem checkCachedRun {S g link sc : Word} {D e most fee dc feeC : Nat} {s : State}
    {whole : List UInt8} (user : Canonical p)
    (check : Linked p I s.mem (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (code : Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (verify : Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee) (frame : GoFrame p H ⟨S, D, 0⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 264 + dc + e ≤ D)
    (call : Calls btcdAMD64CheckSignatureBase link S g s)
    (cache : Cache p lib H dc feeC I s.mem sc) (copies : Copies p lib H)
    (moveCode : Linked p I s.mem (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (at0 : s.regs 0 = sc) (nonzero : sc ≠ 0)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 3) key sig hash)
    (forCache : SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 3 + 56) whole)
    (xonly : key.length = 32) (part : whole.take 64 = sig)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 3 + 8) 8 ≠ 0)
    (room : feeC + fee + feeC ≤ H.room s.mem) :
    Served p lib (Judged p H (feeC + fee + feeC) link S g s.mem
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  generalize at3 : s.regs 3 = a at record forCache full
  have enter : GoEnter p H (256 + dc + e) 8 Ecdsa.Dispatch.here btcdAMD64CheckSignature I s.mem s :=
    call.enter frame check (d := 256 + dc + e) (slots := 8) (by omega) (by decide)
  have low : Dispatch.bare.frame ≤ 256 + dc + e := by show 24 ≤ _; omega
  have kept := Kept.opening (L := Dispatch.bare) (d := 232 + dc + e) enter
    (by show 24 + _ ≤ _; omega) (by decide)
  have top : s.regs 4 - word 24 + word 24 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 24 + word 32 = S := by
    rw [← call.up, word, word]
    bv_decide
  have run : Runs Ecdsa.Dispatch.here (s.regs 4 - word 24 + word 24) (s.regs 14) s := by
    rw [top]
    exact enter.run
  refine Served.block (Dispatch.cachedBare kept check user (by omega) run (at0 ▸ nonzero))
    fun t ⟨m, h, at', t0, t3⟩ => ?_
  have h1 := h.entered at' (by omega)
  have left := h1.effect.grown.room
  have method := at'.enter h.frame cache.check (d := 224 + dc + e) (slots := 24) (by omega)
    (by decide) (by decide)
  have mf := method.frame
  have readI {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      readLE t.mem b n = readLE s.mem b n := mf.read (span.mono fun _ h => h.2)
  have field (off : Nat) (fits : off + 8 ≤ 104) :
      readLE t.mem (a + word off) 8 = readLE s.mem (a + word off) 8 :=
    readI (record.span.field off 8 fits)
  have held : Segwit.Holds t.mem a [(8, 8, readLE s.mem (a + 8) 8), (16, 8, word key.length),
      (24, 8, readLE s.mem (a + 8 + 16) 8), (56, 8, readLE s.mem (a + 56) 8),
      (64, 8, word whole.length), (72, 8, readLE s.mem (a + 56 + 16) 8),
      (80, 8, readLE s.mem (a + 80) 8), (88, 8, 32)] := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact field 8 (by decide)
    · have size := record.key.size
      rw [BitVec.add_assoc] at size
      exact (field 16 (by decide)).trans size
    · have value := field 24 (by decide)
      rw [show a + word 24 = a + 8 + 16 by rw [BitVec.add_assoc]; rfl] at value ⊢
      exact value
    · exact field 56 (by decide)
    · have size := forCache.size
      rw [BitVec.add_assoc] at size
      exact (field 64 (by decide)).trans size
    · have value := field 72 (by decide)
      rw [show a + word 72 = a + 56 + 16 by rw [BitVec.add_assoc]; rfl] at value ⊢
      exact value
    · exact field 80 (by decide)
    · have size := record.hash.size
      rw [BitVec.add_assoc, digest] at size
      exact (field 88 (by decide)).trans size
  have hashA := record.hash.arg mf le_rfl le_rfl rfl
  rw [digest] at hashA
  refine (method_run (R := fun _ m => Described p H I s.mem a key sig hash m) (dv := e + 88)
    method cache copies moveCode code user (by omega) (t0.trans at0) (t3.trans at3)
    (Source.input mf (record.span.mono fun _ h => h.1) (record.span.mono fun _ h => h.2)) held
    (record.key.arg mf le_rfl le_rfl rfl) (forCache.arg mf le_rfl le_rfl rfl) hashA digest
    ⟨record.kept fun x h => mf.same x h.2, h1.effect.cached cached, mf.same⟩
    (fun _ _ _ _ _ _ _ hk _ r => ⟨r.1.kept fun x h => (hk.frame.same x h.2).trans
      (r.2.2 x h.2).symm, hk.effect.cached r.2.1, hk.frame.same⟩)
    (fun _ e' a' r' room' => verifies user calls code verify (by omega) short digest full e' a' r'
      room') (by split <;> simp) (fun valid => ?_) (by omega)).bind
    fun u ⟨back, bit, effect⟩ => ?_
  · unfold Valid at valid
    split at valid
    · rw [part] at valid
      simp [valid]
    exact absurd xonly ‹_›
  have h2 := h.called at' (by omega) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Dispatch.returnedBare h2 check user enter.canonical (at'.back back))
    fun v ⟨run, v0, mem_⟩ => .done ⟨?_, by rw [v0]; exact mask_low bit, ?_⟩
  · rwa [up, call.run.stack, call.link, call.run.thread] at run
  rw [mem_]
  have close := (Kept.close enter h2 low).weaken (next := feeC + fee + feeC) (by omega)
  have bottom : (s.regs 4).toNat < 2 ^ 47 := by
    have w := (enter.frame.held.base enter.frame.held.write).2 0 (by dsimp only; decide)
    rw [BitVec.add_zero] at w
    exact user _ (.inr (.inl w))
  refine { close with kept := fun x safe _ => close.kept x (safe.deeper ?_) fun r mem => ?_ }
  · rw [← call.up, BitVec.toNat_add]
    change _ ≤ (_ + 8) % 2 ^ 64
    omega
  obtain rfl := List.mem_singleton.mp mem
  exact Nat.zero_le _

open BtcLean.Impl.ISA.Taproot (SchnorrRecord) in
open BtcLean.Impl.ISA.X86.Taproot (Judged checkRun) in
/-- Every run of CheckSignature returns the BIP340 verdict for a Schnorr check,
both without a cache and with a cache that finds only checks that pass. -/
theorem checkHeldRun {S g link : Word} {D e most fee dc feeC : Nat} {s : State}
    {whole : List UInt8} (user : Canonical p)
    (check : Linked p I s.mem (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (code : Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (verify : Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee) (frame : GoFrame p H ⟨S, D, 0⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 264 + dc + e ≤ D)
    (call : Calls btcdAMD64CheckSignatureBase link S g s)
    (cache : Held p lib H dc feeC I s.mem (s.regs 0)) (copies : Copies p lib H)
    (moveCode : Linked p I s.mem (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 3) key sig hash)
    (forCache : SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 3 + 56) whole)
    (xonly : key.length = 32) (part : whole.take 64 = sig)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 3 + 8) 8 ≠ 0)
    (room : feeC + fee + feeC ≤ H.room s.mem) :
    Served p lib (Judged p H (feeC + fee + feeC) link S g s.mem
      (Secp256k1.Schnorr.verify key hash sig)) s := by
  rcases cache with none | ⟨nonzero, cache⟩
  · exact (checkRun user check code verify calls frame cached (by omega) call none record short
      digest full (by omega)).bind fun t ⟨run, bit, effect⟩ =>
        .done ⟨run, bit, effect.weaken (by omega)⟩
  exact checkCachedRun user check code verify calls frame cached deep call cache copies moveCode
    rfl nonzero record forCache xonly part short digest full room

end BtcLean.Impl.ISA.X86.SigCache
