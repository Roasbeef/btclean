import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.SigCacheTapChecks
import BtcLean.Impl.ISA.RV64.TaprootHash
import BtcLean.Impl.ISA.RV64.TaprootVerifyEntry
import BtcLean.Impl.ISA.SchnorrAsk

/-!
  # The calls that both Taproot verifiers of btcd make on RV64

  The Verify method of the key path and verifyTapscript of the script path call
  the same signature hash and the same Schnorr check. Each has its own frame.
  This module states both calls for any routine with a known frame, and the
  option for the annex for any table.

  Checked claims:
  * The closure of an annex is an option of the signature hash.
  * After the signature hash the routine has the hash of the reference in a new
    object, or an error.
  * The Schnorr check returns the verdict of the reference for the record in the
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The code, the constants and the services of the method. -/
structure VerifierTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The signature hash. -/
  hash : Tools p lib H depth I start e fee most
  /-- The method, the closure for the annex, and the functions that they
  call. -/
  texts : ∀ t ∈ [(method, btcdRV64TaprootSigVerifierVerify), annexed false,
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline),
    (btcdRV64BufferBytesBase, btcdRV64BufferBytes), (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify)], Linked p I start t
  /-- The method table of a buffer. -/
  table : Constant p I start (btcdRV64WriterITabBase, btcdRV64WriterITab)
  /-- The hash of a slice, which the closure needs. -/
  annex : HashBRuns p lib H e most fee I start
  /-- The write barrier is off. -/
  quiet : Quiet p I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b c d o list : Word}
  {depth low e fee cost i most price top off : Nat} {I : Word → Prop} {start first : Memory}
  {s : State} {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx}
  {l l' : Fields} {area : List (Nat × Nat)} {key sig hash : List UInt8}
  {annex : Option (List UInt8)} {os : List (Word × Nat)} {sc : Word}

/-- A closure in memory that holds an annex is an option of the signature
hash. -/
theorem annex_serves {m : Memory} {A : StackArea} {script : Bool} {a : List UInt8} {n : Nat}
    (tools : VerifierTools p lib H n I start e fee most) (code : Linked p I start (annexed script))
    (frame : GoFrame p H A g I start m) (deep : 8 ≤ e) (align : o.toNat % 8 = 0)
    (read : Span p.readable o 32)
    (mem : (o, 32) ∈ os) (entry : readLE m o 8 = (annexed script).1)
    (ptr : readLE m (o + 8) 8 = readLE start c 8)
    (len : readLE m (o + 16) 8 = readLE start (c + 8) 8)
    (cap : readLE m (o + 24) 8 = readLE start (c + 16) 8)
    (slice : SliceAt (fun x => p.readable x ∧ I x) start c a)
    (long : (Script.Sighash.serializeScriptCode a).length ≤ most) :
    Choice p lib H (e + 88) (annexCost H fee) (Among I os) m o fun x => (some a, x.2) := by
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) : Linked p (Among I os) m x :=
    h.widen frame
  have small : (word a.length).toNat = a.length :=
    Nat.mod_eq_of_lt (by have := slice.room; have := (readLE start (c + 16) 8).isLt; omega)
  exact annexOption (wide code)
    (fun t mem => wide (tools.hash.texts t mem)) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (tools.table.widen frame)
    ((tools.hash.types .buffer).widen frame) tools.hash.makes
    (tools.hash.writers.widen (fun _ => .inl) frame.same)
    (tools.annex.widen (fun _ => .inl) frame.same) deep align
    (Among.span (r := (o, 32)) read mem) entry ptr (len.trans slice.size)
    (by rw [cap]; exact slice.room) (slice.span.mono fun _ h => ⟨h.1, .inl h.2⟩)
    ((frame.argument (by rw [small]; exact slice.span.mono fun _ h => h.2)).trans slice.bytes) long
    ⟨tools.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (frame.read (tools.quiet.1.mono fun _ h => h.2)).trans tools.quiet.2⟩

/-- A routine calls the signature hash with the table `list` of options. -/
theorem ReadyIn.hashed (tools : Tools p lib H (depth - 192) I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first here l cost s)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨sp, depth, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs)
    (passes : Passes v list (word cs.length) s.regs) (ret : s.regs 1 = b)
    (even : b &&& ~~~1 = b) (deep : e + 256 ≤ depth ∧ low + 192 ≤ depth)
    (room : cost + totalCost H fee price cs ≤ H.room first) (sub : ∀ f ∈ l', f ∈ l)
    (avoid : Avoid l' [(8, 80)] top) (within : Within [(8, 80)] area) (inner : 88 ≤ top) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first b l'
        (cost + totalCost H fee price cs) t ∧
      Returned p H ⟨sp, depth, top⟩ I s.mem (Script.Sighash.taproot outs tx i kind (picked cs).1
        (picked cs).2) t) s := by
  have frame := h.locals.frame
  have entry := (frame.enter (d := depth) (top := 88) (Nat.le_refl _) inner).sources own
  have same : tx.body = TxRead.body s.mem v.tx :=
    body_.trans (given.tx.body fun x mem => frame.same x mem.2).symm
  refine .bind (Taproot.run (tools.widen frame) (given.kept frame.same fun _ => .inl) same offers
    passes h.pc h.stack (by rw [h.thread]; exact entry) h.locals.cached deep
    (by rw [ret]; exact even) (by have := h.locals.effect.grown.room; omega))
    fun t ⟨back, answer, effect⟩ => .done ?_
  have locals := (h.locals.forget sub).step (os := []) (rs := [(8, 80)]) effect
    (fun _ no => by cases no) avoid within (by simpa using inner)
  refine ⟨⟨back.1.trans ret, back.2.1.trans h.stack, back.2.2.trans h.thread, locals⟩, ?_⟩
  revert answer
  unfold Returned
  split
  · intro ⟨d, t10, t11, t12, t13, t14, mine, free, bytes⟩
    exact ⟨d, t10, t11, t12, t13, t14, mine.taller frame free fun _ => .inl, free, bytes⟩
  exact id

/-- A routine calls checkSignature with its signature cache and a record at
offset `off` of its frame. -/
theorem ReadyIn.checked (tools : VerifierTools p lib H low I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first btcdRV64CheckSignatureBase l cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (ret : s.regs 1 = b) (even : b &&& ~~~1 = b)
    (arg : s.regs 10 = sc) (at_ : s.regs 11 = sp + word off)
    (holds : ∀ f ∈ checkFields off start c d ++ wholeFields off start c, f ∈ l)
    (own : GoOwned p H ⟨sp, depth, top⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 104 ≤ depth) (line : off % 8 = 0) (fits : off + 104 ≤ top)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first b l (cost + fee) t ∧
      t.regs 10 &&& 0xff = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0)) s := by
  have frame := h.locals.frame
  have fields := checkFields_record frame
    (fun f mem => h.locals.holds f (holds f (List.mem_append_left _ mem))) record own.read bytes
    size line fits
  obtain ⟨C, checks, allowed⟩ := cache
  have inner : GoFrame p H ⟨sp, depth, 0⟩ g (Among I [(sp + word off, 104), (d, 32)]) s.mem
      s.mem := by
    refine (frame.enter (d := depth) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).sources
      fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Source.slot frame (Nat.le_refl _) (Nat.zero_le off) fits
    exact (Source.owned own).enter frame (Nat.le_refl _) (Nat.zero_le _)
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) :
      Linked p (Among I [(sp + word off, 104), (d, 32)]) s.mem x := h.widen frame
  have keyPtr : readLE s.mem (sp + word off + 8) 8 = readLE start c 8 := by
    rw [BitVec.add_assoc, show word off + 8 = word (off + 8) from (BitVec.ofNat_add _ _).symm]
    exact h.locals.holds (off + 8, 8, _) (holds _ (List.mem_append_left _ (.tail _ (.head _))))
  refine .bind (checks _ s key sig hash depth (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp)))
    (by rw [h.stack, h.thread]; exact inner) deep h.locals.cached h.pc
    (by rw [ret]; exact even) (by rw [arg]; exact allowed.now (fun _ => .inl) frame.same)
    (by rw [at_]; exact fields) (fun nonzero => by
      obtain ⟨long, whole, slice, part⟩ := record.whole (arg ▸ nonzero)
      rw [at_]
      exact ⟨whole, wholeFields_slice frame
        (fun f mem => h.locals.holds f (holds f (List.mem_append_right _ mem))) slice, long, part⟩)
    short size
    (by rw [at_, keyPtr]; exact record.full)
    (by have := h.locals.effect.grown.room; omega))
    fun u ⟨back, bit, more⟩ => .done ⟨⟨back.1.trans ret, back.2.1.trans h.stack,
      back.2.2.trans h.thread, ?_⟩, bit⟩
  rw [h.stack] at more
  exact h.locals.step (os := []) (rs := []) more (fun _ no => by cases no)
    (fun f mem => ⟨h.locals.inside f mem, fun _ no => by cases no⟩) (List.forall_mem_nil _)
    (List.forall_mem_nil _)

end BtcLean.Impl.ISA.RV64.Taproot
