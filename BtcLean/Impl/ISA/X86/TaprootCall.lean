import BtcLean.Impl.ISA.SchnorrAsk
import BtcLean.Impl.ISA.X86.SchnorrCheck
import BtcLean.Impl.ISA.X86.SigCacheTapCache
import BtcLean.Impl.ISA.X86.TaprootHash
import BtcLean.Impl.ISA.X86.TaprootVerifyEntry

/-!
  # The calls of the btcd Taproot verifiers on x86-64

  The verifier of the key path and the verifier of the script path make the
  same three steps in frames of different sizes. They put closures in a table,
  they call the signature hash with that table, and they describe the check of
  the signature to checkSignature.

  Checked claims:
  * A closure that holds an annex serves the signature hash.
  * The call of the signature hash returns the hash of the reference.
  * The call of checkSignature returns the BIP340 verdict, for any contract of
    checkSignature with the signature caches that it allows, and so with no
    cache.
  * The calls keep the known words of the frame outside the argument slots.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
  texts : ∀ t ∈ [(method, btcdAMD64TaprootSigVerifierVerify), annexed false,
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64BufferBytesBase, btcdAMD64BufferBytes), (btcdAMD64HashBBase, btcdAMD64HashB),
    (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature),
    (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck),
    (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify)], Linked p I start t
  /-- The method table of a buffer. -/
  table : Constant p I start (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
  /-- The hash of a slice, which the closure needs. -/
  annex : HashBRuns p lib H e most fee I start
  /-- The calls of the BIP340 package. -/
  schnorr : SchnorrCalls p lib H e most fee
  /-- The write barrier is off. -/
  quiet : Quiet p I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b c d o list : Word}
  {depth low e fee cost i most price top off : Nat} {I : Word → Prop} {start first : Memory}
  {s : State} {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {tx : Tx}
  {l l' : Fields} {area : List (Nat × Nat)} {key sig hash : List UInt8}
  {annex : Option (List UInt8)} {os : List (Word × Nat)}

/-- A closure in memory that holds an annex is an option of the signature
hash. -/
theorem annex_serves {m : Memory} {A : StackArea} {script : Bool} {a : List UInt8} {n : Nat}
    (tools : VerifierTools p lib H n I start e fee most) (code : Linked p I start (annexed script))
    (frame : GoFrame p H A g I start m) (deep : 16 ≤ e) (read : Span p.readable o 32)
    (mem : (o, 32) ∈ os) (entry : readLE m o 8 = (annexed script).1)
    (ptr : readLE m (o + 8) 8 = readLE start c 8)
    (len : readLE m (o + 16) 8 = readLE start (c + 8) 8)
    (cap : readLE m (o + 24) 8 = readLE start (c + 16) 8)
    (slice : SliceAt (fun x => p.readable x ∧ I x) start c a)
    (long : (Script.Sighash.serializeScriptCode a).length ≤ most) :
    Choice p lib H (e + 96) (annexCost H fee) (Among I os) m o fun x => (some a, x.2) := by
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I start x) : Linked p (Among I os) m x :=
    h.widen frame
  have small : (word a.length).toNat = a.length :=
    Nat.mod_eq_of_lt (by have := slice.room; have := (readLE start (c + 16) 8).isLt; omega)
  exact annexOption tools.hash.user (wide code)
    (fun t mem => wide (tools.hash.texts t mem)) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp))) (tools.table.widenX86 frame)
    ((tools.hash.types .buffer).widenX86 frame) tools.hash.makes
    (tools.hash.writers.widen (fun _ => .inl) fun x mem => frame.same x mem)
    (tools.annex.widen (fun _ => .inl) fun x mem => frame.same x mem) deep
    (Among.span (r := (o, 32)) read mem) entry ptr (len.trans slice.size)
    (by rw [cap]; exact slice.room.1) (slice.span.mono fun _ h => ⟨h.1, .inl h.2⟩)
    ((frame.argument (by rw [small]; exact slice.span.mono fun _ h => h.2)).trans slice.bytes) long
    ⟨tools.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (frame.read (tools.quiet.1.mono fun _ h => h.2)).trans tools.quiet.2⟩

/-- A routine calls the signature hash with the table `list` of options. -/
theorem ReadyIn.hashed (tools : Tools p lib H (depth - 192) I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first (Calls here b sp g) l cost s)
    (given : Given p I start v kind i outs most) (body_ : tx.body = TxRead.body start v.tx)
    (own : ∀ r ∈ os, Source p H ⟨s.regs 4, depth - 8, 88⟩ s.mem r.1 r.2)
    (offers : Offers p lib H low price (Among I os) s.mem list cs) (passes : Passes v s.regs)
    (table : (0, 8, list) ∈ l ∧ (8, 8, word cs.length) ∈ l)
    (deep : e + 272 ≤ depth ∧ low + 200 ≤ depth) (room : cost + totalCost H fee price cs ≤
      H.room first)
    (sub : ∀ f ∈ l', f ∈ l) (avoid : Avoid l' [(24, 56)] top) (within : Within [(24, 56)] area)
    (inner : 80 ≤ top) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first (Runs b sp g) l'
        (cost + totalCost H fee price cs) t ∧
      Returned p H ⟨sp, depth, top⟩ I s.mem (Script.Sighash.taproot outs tx i kind (picked cs).1
        (picked cs).2) t) s := by
  have frame := h.locals.frame
  have entry := (h.run.enter (d := depth - 8) (slots := 88) frame (tools.texts _ (.head _))
    (by omega) (by omega)).frame.sources own
  have same : tx.body = TxRead.body s.mem v.tx :=
    body_.trans (given.tx.body fun x mem => frame.same x mem.2).symm
  have at_ : s.regs 4 = sp - 8 := h.run.run.stack
  have stack : Holds s.mem (sp - 8) (onStack b list (word cs.length)) := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    have zero := h.know _ table.1
    have eight := h.know _ table.2
    dsimp only at zero eight
    rcases mem with rfl | rfl | rfl <;> dsimp only
    · rw [show sp - 8 + word 0 = sp - 8 from BitVec.add_zero _]
      exact h.run.link
    · rw [show sp - 8 + word 8 = sp + word 0 by simp only [word]; bv_decide]
      exact zero
    rw [show sp - 8 + word 16 = sp + word 8 by simp only [word]; bv_decide]
    exact eight
  rw [at_, h.run.run.thread] at entry
  have less : depth - 192 = depth - 8 - 184 := by omega
  refine .bind (Taproot.run (S := sp - 8) (D := depth - 8) (less ▸ tools.widen frame)
    (given.kept frame.same fun _ => .inl) same offers
    passes h.run.run stack entry h.locals.cached (by omega) h.run.canonical
    (by have := h.locals.effect.grown.room; omega)) fun t ⟨back, answer, effect⟩ => .done ?_
  have total : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, top⟩ [(24, 56)])
      (totalCost H fee price cs) s.mem t.mem := by
    refine frame.lift (k := 8) (by dsimp only; omega) effect fun r mem => .inr ?_
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨_, .head _, ?_⟩
    rw [show sp - 8 + 32 = sp + word 24 by simp only [word]; bv_decide]
    exact .refl _
  have locals := (h.locals.forget sub).step (os := []) (rs := [(24, 56)]) total
    (fun _ no => by cases no) avoid within (by simpa using inner)
  rw [BitVec.sub_add_cancel] at back
  refine ⟨⟨back, locals⟩, ?_⟩
  revert answer
  unfold Returned
  split
  · intro ⟨d, t0, t3, t1, t7, t6, mine, free, bytes⟩
    have deeper := frame.deeper (k := 8) (by dsimp only; omega) rfl
    have mine : GoOwned p H (StackArea.deeper ⟨sp, depth, top⟩ 8) I d 32 t.mem :=
      GoOwned.taller (a := StackArea.deeper ⟨sp, depth, top⟩ 8) (top := 88) mine deeper free
        fun _ => .inl
    exact ⟨d, t0, t3, t1, t7, t6, mine.higher (k := 8) frame (by dsimp only; omega), free, bytes⟩
  exact id

/-- A routine calls checkSignature with a record at offset `off` of its frame
and a signature cache that `C` allows, for a contract of checkSignature with
the caches that `C` allows. With a cache memmove is linked, the record holds
the signature for the cache, whose first 64 bytes are the signature, and the
key has 32 bytes. -/
theorem ReadyIn.checkedBy {C : (Word → Prop) → Memory → Word → Prop} {base : Nat}
    (tools : VerifierTools p lib H low I start e fee most)
    {sc : Word} (checks : SigCache.TapChecks p lib H base most fee C)
    (h : ReadyIn top area p H sp g depth I start first
      (Calls btcdAMD64CheckSignatureBase b sp g) l cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : C (Among I [(sp + word off, 104), (d, 32)]) s.mem (s.regs 0))
    (move : s.regs 0 ≠ 0 → Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (whole : s.regs 0 ≠ 0 → ∃ whole, SliceAt
      (fun x => p.readable x ∧ Among I [(sp + word off, 104), (d, 32)] x) s.mem
      (sp + word off + 56) whole ∧ key.length = 32 ∧ whole.take 64 = sig)
    (at_ : s.regs 3 = sp + word off)
    (holds : ∀ f ∈ checkFields off start c d, f ∈ l)
    (own : GoOwned p H ⟨sp, depth, top⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : base ≤ depth) (line : off % 8 = 0) (fits : off + 104 ≤ top)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first (Runs b sp g) l
        (cost + fee) t ∧
      t.regs 0 &&& 0xff = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0)) s := by
  have frame := h.locals.frame
  have fields := checkFields_record frame (fun f mem => h.locals.holds f (holds f mem)) record
    own.read bytes size line fits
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
    exact h.locals.holds (off + 8, 8, _) (holds _ (.tail _ (.head _)))
  refine .bind (checks tools.hash.user _ sp g b s key sig hash depth
    (wide (tools.texts _ (by simp))) (wide (tools.texts _ (by simp)))
    (wide (tools.texts _ (by simp))) inner deep h.locals.cached h.run cache
    (by rw [at_]; exact fields) (fun nonzero => ⟨wide (move nonzero), by
      rw [at_]; exact whole nonzero⟩) short size
    (by rw [at_, keyPtr]; exact record.full)
    (by have := h.locals.effect.grown.room; omega))
    fun u ⟨ret, bit, more⟩ => .done ⟨⟨ret, ?_⟩, bit⟩
  exact h.locals.step (os := []) (rs := []) more (fun _ no => by cases no)
    (fun f mem => ⟨h.locals.inside f mem, fun _ no => by cases no⟩) (List.forall_mem_nil _)
    (List.forall_mem_nil _)

/-- A routine calls checkSignature with its signature cache `sc` and a record at
offset `off` of its frame. The verifier holds the cache, and CheckSignature
meets its contract for that cache. -/
theorem ReadyIn.checkedWith {base : Nat} {sc : Word}
    (tools : VerifierTools p lib H low I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first
      (Calls btcdAMD64CheckSignatureBase b sp g) l cost s)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (cache : SigCache.TapCache p lib H base most fee I start sc)
    (arg : s.regs 0 = sc) (at_ : s.regs 3 = sp + word off)
    (holds : ∀ f ∈ checkFields off start c d ++ wholeFields off start c, f ∈ l)
    (own : GoOwned p H ⟨sp, depth, top⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : base ≤ depth) (line : off % 8 = 0) (fits : off + 104 ≤ top)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first (Runs b sp g) l
        (cost + fee) t ∧
      t.regs 0 &&& 0xff = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0)) s := by
  obtain ⟨C, checks, allowed⟩ := cache
  have frame := h.locals.frame
  refine h.checkedBy tools checks record
    (by rw [arg]; exact allowed.lasts _ _ (fun _ => .inl) frame.same)
    (fun nonzero => allowed.move (arg ▸ nonzero)) (fun nonzero => ?_) at_
    (fun f mem => holds f (List.mem_append_left _ mem)) own bytes size deep line fits short room
  obtain ⟨long, whole, slice, part⟩ := record.whole (arg ▸ nonzero)
  exact ⟨whole, wholeFields_slice frame
    (fun f mem => h.locals.holds f (holds f (List.mem_append_right _ mem))) slice, long, part⟩

/-- A routine calls checkSignature with a record at offset `off` of its frame
and no signature cache. -/
theorem ReadyIn.checked (tools : VerifierTools p lib H low I start e fee most)
    (h : ReadyIn top area p H sp g depth I start first
      (Calls btcdAMD64CheckSignatureBase b sp g) l cost s)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex)
    (cache : s.regs 0 = 0) (at_ : s.regs 3 = sp + word off)
    (holds : ∀ f ∈ checkFields off start c d, f ∈ l)
    (own : GoOwned p H ⟨sp, depth, top⟩ I d 32 s.mem)
    (bytes : ShaReply.argument s.mem d 32 = hash) (size : hash.length = 32)
    (deep : e + 128 ≤ depth) (line : off % 8 = 0) (fits : off + 104 ≤ top)
    (short : key.length ≤ most ∧ sig.length ≤ most) (room : cost + fee ≤ H.room first) :
    Served p lib (fun t => ReadyIn top area p H sp g depth I start first (Runs b sp g) l
        (cost + fee) t ∧
      t.regs 0 &&& 0xff = (if Secp256k1.Schnorr.verify key hash sig then 1 else 0)) s :=
  h.checkedBy tools (SigCache.tapChecks_nil tools.schnorr) record cache
    (fun nonzero => absurd cache nonzero) (fun nonzero => absurd cache nonzero) at_ holds own
    bytes size deep line fits short room

end BtcLean.Impl.ISA.X86.Taproot
