import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TreeTools

/-!
  # The calls that build and hash a pair of nodes in btcd on RV64

  The branch hash and the tweak hash put two slices of 32 bytes in a new slice
  and pass it to TaggedHash. This module states the calls of the allocator, of
  the byte move and of the tagged hash for any routine with a known frame.

  Checked claims:
  * The move writes the source bytes to a part of a new object and keeps the
    frame.
  * The tagged hash of a new object is in another new object.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b o src ptr cap : Word}
  {depth e fee cost most top n k off N : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {area : List (Nat × Nat)} {post : State → Prop} {msg : List UInt8}

namespace ReadyIn

/-- The current memory can serve as the first memory of the next block. -/
theorem restart (h : ReadyIn top area p H sp g depth I start first a l cost s) :
    ReadyIn top area p H sp g depth I start s.mem a l 0 s :=
  ⟨h.pc, h.stack, h.thread, h.locals.frame, .refl, h.locals.holds, h.locals.inside,
    h.locals.cached⟩

/-- A block that started at the current memory continues the routine. -/
theorem resume {l' : Fields} {t : State}
    (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem b l' 0 t) :
    ReadyIn top area p H sp g depth I start first b l' cost t :=
  ⟨k.pc, k.stack, k.thread, k.locals.frame, h.locals.effect.trans k.locals.effect, k.locals.holds,
    k.locals.inside, k.locals.cached⟩

/-- A part of the routine that started at the current memory continues it. -/
theorem follow {l' : Fields} {t : State} {more : Nat}
    (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem b l' more t) :
    ReadyIn top area p H sp g depth I start first b l' (cost + more) t :=
  ⟨k.pc, k.stack, k.thread, k.locals.frame, h.locals.effect.trans k.locals.effect, k.locals.holds,
    k.locals.inside, k.locals.cached⟩

/-- The later steps of a routine keep the known fields of an object. -/
theorem fields {known : Fields} {t : State} {more : Nat} {l' : Fields}
    (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem b l' more t)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o N s.mem) (holds : Segwit.Holds s.mem o known)
    (within : ∀ f ∈ known, f.1 + f.2.1 ≤ N) (inner : ∀ r ∈ area, r.1 + r.2 ≤ top) :
    GoOwned p H ⟨sp, depth, top⟩ I o N t.mem ∧ Segwit.Holds t.mem o known :=
  ⟨own.after k.locals.effect.grown, fun f mem =>
    (k.locals.effect.read (own.safe.field f.1 f.2.1 (within f mem))
      ((own.parts h.locals.frame inner).field f.1 f.2.1 (within f mem))).trans (holds f mem)⟩

/-- A block that changes only the frame keeps a new object. -/
theorem keeps {l' : Fields} {t : State}
    (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem b l' 0 t)
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first s.mem [(o, N)])
    (inner : ∀ r ∈ area, r.1 + r.2 ≤ top) :
    GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, N)] ∧
      ∀ n, n ≤ N → n < 2 ^ 64 →
        ShaReply.argument t.mem o (word n) = ShaReply.argument s.mem o (word n) := by
  have owned := (own _ (List.mem_singleton_self _)).1
  have effect := k.locals.effect
  refine ⟨fun r one => ?_, fun n le small => ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨owned.after effect.grown, (own _ one).2⟩
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  refine effect.argument (by
    rw [width]
    exact ⟨by have := owned.safe.1; dsimp only at this ⊢; omega,
      fun i hi => owned.safe.2 i (by dsimp only; omega)⟩) ?_
  rw [width]
  exact fun r mem i hi => owned.parts h.locals.frame inner r mem i
    (by dsimp only; omega)

/-- The routine asks for an empty slice with room for `n` bytes. -/
theorem slice
    (h : ReadyIn top area p H sp g depth I start first btcdRV64MakeSliceTrampolineBase l cost s)
    (tools : TreeTools p lib H I start e fee most) (deep : e ≤ depth) (ret : s.regs 1 = b)
    (even : b &&& ~~~1 = b) (type : s.regs 10 = btcdRV64ByteTypeBase) (empty : s.regs 11 = 0)
    (size : s.regs 12 = word n) (short : n ≤ most) (room : cost + H.charge n ≤ H.room first)
    (avoid : Avoid l [(8, 24)] top) (within : Within [(8, 24)] area) (fits : 32 ≤ top)
    (next : ∀ t o, t.regs 10 = o → GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, n)] →
      ReadyIn top area p H sp g depth I start first b l (cost + H.charge n) t →
      Served p lib post t) : Served p lib post s := by
  refine h.hop (hopSlice (tools.texts _ (by simp [treeTexts]))) fun u hu regs um => ?_
  have frame := hu.locals.frame
  have grown := hu.locals.effect.grown
  have u1 := (regs 1 (by decide)).trans ret
  refine (tools.calls.make I start n u (hu.enter (code := btcdRV64MakeSlice)
    (tools.texts _ (by simp [treeTexts])) u1 even deep fits) ((regs 10 (by decide)).trans type)
    ((tools.constants (btcdRV64ByteTypeBase, btcdRV64ByteType) (by simp [treeConstants])).now frame)
    ((regs 11 (by decide)).trans empty) ((regs 12 (by decide)).trans size) short
    (by have := grown.room; omega)).run fun t ⟨back, read, write, free, live, effect⟩ => ?_
  refine next t _ rfl (fun r mem => ?_) (hu.reply u1 back effect avoid within fits)
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.fresh frame read write free live, fun i hi was => free i hi (grown.live _ was)⟩

/-- The routine moves `n` bytes to a part of a new object. -/
theorem moveWith
    (h : ReadyIn top area p H sp g depth I start first btcdRV64MemmoveTrampolineBase l cost s)
    (moves : Moves p lib)
    (jump : Linked p I start (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline))
    (code : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove)) (ret : s.regs 1 = b)
    (even : b &&& ~~~1 = b)
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first s.mem [(o, N)])
    (dst : s.regs 10 = o + word off) (from_ : s.regs 11 = src) (size : s.regs 12 = word n)
    (fits : off + n ≤ N) (small : n < 2 ^ 64) (read : Span p.readable src n)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l cost t →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, N)] →
      ShaReply.argument t.mem (o + word off) (word n) = ShaReply.argument s.mem src (word n) →
      (∀ i, i < off → t.mem (o + word i) = s.mem (o + word i)) → Served p lib post t) :
    Served p lib post s := by
  refine h.hop (hopMove jump) fun u hu regs um => ?_
  have frame := hu.locals.frame
  have u1 := (regs 1 (by decide)).trans ret
  have u10 := (regs 10 (by decide)).trans dst
  have u11 := (regs 11 (by decide)).trans from_
  have u12 := (regs 12 (by decide)).trans size
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  have owned := (own _ (List.mem_singleton_self _)).1
  refine moves.run ⟨hu.pc, code.now frame, by rw [u1]; exact even,
    by rw [u11, u12, width]; exact read,
    by rw [u10, u12, width]; exact owned.write.field off n fits⟩ fun t reply => ?_
  have mem := reply.mem
  rw [u10, u11, u12, um] at mem
  have framed := LegacyBuffer.move_frame s.mem (o + word off) src (word n)
  rw [width, ← mem] at framed
  have writes : Changes [(o, N)] s.mem t.mem :=
    .framed (fun a k gap => framed a k (gap.storeField _ _ fits)) (List.mem_singleton_self _)
  have locals := h.locals.object own writes
  refine next t ⟨reply.pc.trans u1, reply.stack.trans hu.stack, reply.thread.trans hu.thread,
    locals⟩ (fun r one => ?_) ?_ fun i hi => ?_
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨owned.after (owned.own (C := writerAssert) (List.mem_singleton_self _) writes).grown,
      (own _ one).2⟩
  · unfold ShaReply.argument
    congr 1
    funext i
    rw [mem]
    exact congrArg UInt8.ofBitVec (LegacyBuffer.move_byte i.val i.isLt)
  · have wide := owned.read.1
    have gap : DisjointRead (o + word off) n (o + word i) 1 := by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [show o + word i + word 0 = o + word i from BitVec.add_zero _,
        show o + word i - (o + word off) = word i - word off by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
            ← BitVec.sub_eq_add_neg]; ring_nf, BitVec.toNat_sub, word, word, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    exact ISA.byte_same (framed _ _ gap)

/-- The same move with the tools of a hash. -/
theorem move
    (h : ReadyIn top area p H sp g depth I start first btcdRV64MemmoveTrampolineBase l cost s)
    (tools : TreeTools p lib H I start e fee most) (ret : s.regs 1 = b) (even : b &&& ~~~1 = b)
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first s.mem [(o, N)])
    (dst : s.regs 10 = o + word off) (from_ : s.regs 11 = src) (size : s.regs 12 = word n)
    (fits : off + n ≤ N) (small : n < 2 ^ 64) (read : Span p.readable src n)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l cost t →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, N)] →
      ShaReply.argument t.mem (o + word off) (word n) = ShaReply.argument s.mem src (word n) →
      (∀ i, i < off → t.mem (o + word i) = s.mem (o + word i)) → Served p lib post t) :
    Served p lib post s :=
  h.moveWith tools.moves (tools.texts _ (by simp [treeTexts])) (tools.texts _ (by simp [treeTexts]))
    ret even own dst from_ size fits small read next

/-- The routine passes a new object to TaggedHash. -/
theorem tagged (h : ReadyIn top area p H sp g depth I start first btcdRV64TaggedHashBase l cost s)
    (tools : TreeTools p lib H I start e fee most) (tag : TapTag) (deep : e ≤ depth)
    (ret : s.regs 1 = b) (even : b &&& ~~~1 = b) (text : s.regs 10 = tag.rv64.2.1)
    (len : s.regs 11 = word tag.size ∧ s.regs 12 = word tag.size) (list : s.regs 13 = sp + word off)
    (one : s.regs 14 = 1) (line : off % 8 = 0) (away : 56 ≤ off)
    (inside : off + 24 ≤ top) (a0 : (off, 8, ptr) ∈ l) (a1 : (off + 8, 8, word msg.length) ∈ l)
    (a2 : (off + 16, 8, cap) ∈ l) (room : msg.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (own : GoOwned p H ⟨sp, depth, top⟩ I ptr N s.mem) (fits : msg.length ≤ N)
    (bytes : ShaReply.argument s.mem ptr (word msg.length) = msg) (short : msg.length ≤ most)
    (avoid : Avoid l [(8, 48)] top) (within : Within [(8, 48)] area)
    (left : cost + fee ≤ H.room first)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l (cost + fee) t →
      GoOwned p H ⟨sp, depth, top⟩ I (t.regs 10) 32 t.mem →
      (∀ i, i < 32 → ¬H.live first (t.regs 10 + word i)) →
      ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash tag.name msg →
      Served p lib post t) : Served p lib post s := by
  have frame := h.locals.frame
  have stack := h.stack
  have grown := h.locals.effect.grown
  have shift (i j : Nat) : sp + word i + word j = sp + word (i + j) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  have b0 : readLE s.mem (sp + word off) 8 = ptr := h.know _ a0
  have b1 : readLE s.mem (sp + word off + 8) 8 = word msg.length := by
    rw [show sp + word off + 8 = _ from shift off 8]
    exact h.know _ a1
  have b2 : readLE s.mem (sp + word off + 16) 8 = cap := by
    rw [show sp + word off + 16 = _ from shift off 16]
    exact h.know _ a2
  have source : Source p H ⟨sp, depth, top⟩ s.mem ptr msg.length := by
    have cut {P : Word → Prop} (h : Span P ptr N) : Span P ptr msg.length :=
      ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
    exact ⟨cut own.read, cut own.safe, cut own.off⟩
  refine Served.bind (tools.base.tagged I start tag.name msg s (fun _ => id) (fun _ _ => rfl)
    (h.enter (tools.base.texts (btcdRV64TaggedHashBase, btcdRV64TaggedHash) (by simp [texts])) ret
      even deep (by omega)) (.of_text (tools.tags tag).2 tag.texts_eq.1 (by cases tag <;> rfl)
        (by cases tag <;> decide) text len one
        ⟨by rw [list]; exact (h.get (q := word off) (k := 8) ⟨by
          rw [word, BitVec.toNat_ofNat]; omega, by rw [word, BitVec.toNat_ofNat]; omega, rfl⟩).1,
          by rw [list, b2]; exact room.2⟩
        ⟨?_, by rw [list]; exact b1, by rw [list, b2]; exact room.1, ?_,
          by rw [list, b0]; exact bytes⟩) short (by have := grown.room; omega))
    fun t ⟨back, new, hash, effect⟩ => ?_
  · rw [stack, list]
    exact .slot frame deep away inside
  · rw [stack, list, b0]
    exact source.enter frame deep (by dsimp only; omega)
  exact next t (h.reply ret back effect avoid within (by omega)) (new.owned frame)
    (fun i hi was => new.free i hi (grown.live _ was)) hash

end ReadyIn

end BtcLean.Impl.ISA.RV64.Taproot
