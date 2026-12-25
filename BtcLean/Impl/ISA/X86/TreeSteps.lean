import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.TreeTools

/-!
  # The calls that build and hash a pair of nodes in btcd on x86-64

  The branch hash and the tweak hash put two slices of 32 bytes in a new slice
  and pass it to TaggedHash. This module states the calls of the allocator, of
  the byte move and of the tagged hash for any routine with a known frame.

  Checked claims:
  * The move writes the source bytes to a part of a new object and keeps the
    frame.
  * The tagged hash of a new object is in another new object.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of a function that writes a hash of 32 bytes to the result area
at the stack pointer `S` of its caller. The function may also change its spill
slots, so that `n` bytes change in all. -/
def Hashed (p : Permissions) (H : GoHeap) (S g link : Word) (n : Nat) (hash : List UInt8)
    (cost : Nat) (s t : State) : Prop :=
  Runs link S g t ∧ ShaReply.argument t.mem S 32 = hash ∧
    GoEffect p writerAssert H S [(S, n)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b o src ptr cap : Word}
  {depth e fee cost most top n off N : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {area : List (Nat × Nat)} {post : State → Prop} {msg : List UInt8}
  {c d : State → Prop}

namespace ReadyIn

/-- A verified function returned to the routine. -/
theorem answer {t : State}
    (h : ReadyIn top area p H sp g depth I start first c l cost s) (run : Runs b sp g t)
    (effect : GoEffect p writerAssert H sp [(sp, n)] fee s.mem t.mem)
    (avoid : Avoid l [(0, n)] top) (within : Within [(0, n)] area) (inner : n ≤ top) :
    ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + fee) t :=
  ⟨run, h.locals.step (os := []) (rs := [(0, n)])
    (by simpa [GoLocals.parts, word] using effect) (fun _ no => by cases no) avoid within
    (by simpa using inner)⟩

/-- The current memory can serve as the first memory of the next block. -/
theorem restart (h : ReadyIn top area p H sp g depth I start first c l cost s) :
    ReadyIn top area p H sp g depth I start s.mem c l 0 s :=
  ⟨h.run, h.locals.frame, .refl, h.locals.holds, h.locals.inside, h.locals.cached⟩

/-- A block that started at the current memory continues the routine. -/
theorem resume {l' : Fields} {t : State}
    (h : ReadyIn top area p H sp g depth I start first c l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem d l' 0 t) :
    ReadyIn top area p H sp g depth I start first d l' cost t :=
  ⟨k.run, k.locals.frame, h.locals.effect.trans k.locals.effect, k.locals.holds,
    k.locals.inside, k.locals.cached⟩

/-- A part of the routine that started at the current memory continues it. -/
theorem follow {l' : Fields} {t : State} {more : Nat}
    (h : ReadyIn top area p H sp g depth I start first c l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem d l' more t) :
    ReadyIn top area p H sp g depth I start first d l' (cost + more) t :=
  ⟨k.run, k.locals.frame, h.locals.effect.trans k.locals.effect, k.locals.holds,
    k.locals.inside, k.locals.cached⟩

/-- The later steps of a routine keep the known fields of an object. -/
theorem fields {known : Fields} {t : State} {more : Nat} {l' : Fields}
    (h : ReadyIn top area p H sp g depth I start first c l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem d l' more t)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o N s.mem) (holds : Segwit.Holds s.mem o known)
    (within : ∀ f ∈ known, f.1 + f.2.1 ≤ N) (inner : ∀ r ∈ area, r.1 + r.2 ≤ top) :
    GoOwned p H ⟨sp, depth, top⟩ I o N t.mem ∧ Segwit.Holds t.mem o known :=
  ⟨own.after k.locals.effect.grown, fun f mem =>
    (k.locals.effect.read (own.safe.field f.1 f.2.1 (within f mem))
      ((own.parts h.locals.frame inner).field f.1 f.2.1 (within f mem))).trans (holds f mem)⟩

/-- A block that changes only the frame keeps a new object. -/
theorem keeps {l' : Fields} {t : State}
    (h : ReadyIn top area p H sp g depth I start first c l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem d l' 0 t)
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
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64MakeSliceBase b sp g) l
      cost s)
    (tools : TreeTools p lib H I start e fee most) (deep : 8 + e ≤ depth)
    (type : s.regs 0 = btcdAMD64ByteTypeBase) (empty : s.regs 3 = 0) (size : s.regs 1 = word n)
    (short : n ≤ most) (room : cost + H.charge n ≤ H.room first)
    (avoid : Avoid l [(0, 24)] top) (within : Within [(0, 24)] area) (fits : 24 ≤ top)
    (next : ∀ t o, t.regs 0 = o → GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, n)] →
      ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + H.charge n) t →
      Served p lib post t) : Served p lib post s := by
  have frame := h.locals.frame
  have grown := h.locals.effect.grown
  refine (tools.calls.make I start n s (h.run.enter (code := btcdAMD64MakeSlice) frame
    (tools.texts _ (by simp [treeTexts])) deep (by omega)) type
    ((tools.constants (btcdAMD64ByteTypeBase, btcdAMD64ByteType) (by simp [treeConstants])).now
      frame) empty size short
    (by have := grown.room; omega)).run fun t ⟨back, read, write, free, live, effect⟩ => ?_
  refine next t _ rfl (fun r mem => ?_) (h.reply (by omega) back effect avoid within fits)
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.fresh frame read write free live, fun i hi was => free i hi (grown.live _ was)⟩

/-- The routine moves `n` bytes to a part of a new object. -/
theorem move
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64MemmoveBase b sp g) l
      cost s)
    (tools : TreeTools p lib H I start e fee most) (deep : 8 ≤ depth)
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first s.mem [(o, N)])
    (dst : s.regs 0 = o + word off) (from_ : s.regs 3 = src) (size : s.regs 1 = word n)
    (fits : off + n ≤ N) (small : n < 2 ^ 64) (read : Span p.readable src n)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first (Runs b sp g) l cost t →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, N)] →
      ShaReply.argument t.mem (o + word off) (word n) = ShaReply.argument s.mem src (word n) →
      (∀ i, i < off → t.mem (o + word i) = s.mem (o + word i)) → Served p lib post t) :
    Served p lib post s := by
  have frame := h.locals.frame
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  have owned := (own _ (List.mem_singleton_self _)).1
  have inner := owned.callee frame (k := 8) (d := 0) (top := 8) deep (by omega)
  refine (tools.copies I start s (h.run.enter (code := btcdAMD64Memmove) frame
    (tools.texts _ (by simp [treeTexts])) deep (by omega))
    (by rw [from_, size, width]; exact read)
    (by rw [dst, size, width]; exact owned.write.field off n fits)
    (by rw [dst, size, width, h.run.run.stack]; exact inner.off.field off n fits)).run
    fun t ⟨back, mem⟩ => ?_
  rw [dst, from_, size] at mem
  have framed := LegacyBuffer.move_frame s.mem (o + word off) src (word n)
  rw [width, ← mem] at framed
  have writes : Changes [(o, N)] s.mem t.mem :=
    .framed (fun a k gap => framed a k (gap.storeField _ _ fits)) (List.mem_singleton_self _)
  refine next t ⟨h.run.back back, h.locals.object own writes⟩ (fun r one => ?_) ?_ fun i hi => ?_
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

/-- The routine passes a new object to TaggedHash. -/
theorem tagged
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64TaggedHashBase b sp g) l
      cost s)
    (tools : TreeTools p lib H I start e fee most) (tag : TapTag) (deep : 8 + e ≤ depth)
    (text : s.regs 0 = tag.x86.2.1)
    (len : s.regs 3 = word tag.size ∧ s.regs 1 = word tag.size) (list : s.regs 7 = sp + word off)
    (one : s.regs 6 = 1 ∧ s.regs 8 = 1) (line : off % 8 = 0) (away : 48 ≤ off)
    (inside : off + 24 ≤ top) (a0 : (off, 8, ptr) ∈ l) (a1 : (off + 8, 8, word msg.length) ∈ l)
    (a2 : (off + 16, 8, cap) ∈ l) (room : msg.length ≤ cap.toNat)
    (own : GoOwned p H ⟨sp, depth, top⟩ I ptr N s.mem) (fits : msg.length ≤ N)
    (bytes : ShaReply.argument s.mem ptr (word msg.length) = msg) (short : msg.length ≤ most)
    (avoid : Avoid l [(0, 48)] top) (within : Within [(0, 48)] area)
    (left : cost + fee ≤ H.room first)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + fee) t →
      GoOwned p H ⟨sp, depth, top⟩ I (t.regs 0) 32 t.mem →
      (∀ i, i < 32 → ¬H.live first (t.regs 0 + word i)) →
      ShaReply.argument t.mem (t.regs 0) 32 = Secp256k1.taggedHash tag.name msg →
      Served p lib post t) : Served p lib post s := by
  have frame := h.locals.frame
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
  have align : (sp + word off).toNat % 8 = 0 := by
    have := frame.aligned
    dsimp only at this
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine (tools.calls.tagged tag I start msg s (h.run.enter frame
    (tools.base.texts (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash) (by simp [texts])) deep
      (by omega)) text len.1 len.2 ((tools.tags tag).2.now frame) one.1 one.2
    (by rw [list]; exact align) ?_
    (by rw [list]; exact b1) (by rw [list, b2]; exact room) ?_ (by rw [list, b0]; exact bytes)
    short (by have := grown.room; omega)).run
    fun t ⟨back, read, write, free, live, hash, effect⟩ => ?_
  · rw [list]
    exact h.run.slot (k := 48) frame deep away inside
  · rw [list, b0]
    exact h.run.source frame deep (by omega) source
  exact next t (h.reply (by omega) back effect avoid within (by omega))
    (.fresh frame read write free live) (fun i hi was => free i hi (grown.live _ was)) hash

end ReadyIn

end BtcLean.Impl.ISA.X86.Taproot
