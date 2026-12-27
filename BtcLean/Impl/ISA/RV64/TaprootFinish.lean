import BtcLean.Impl.ISA.RV64.TaprootExtension

/-!
  # The tagged hash and the return of the btcd BIP341 signature hash on RV64

  At the end the function takes the bytes of its buffer as a slice. It passes
  the slice to TaggedHash and returns the 32 bytes of the result.

  Checked claims:
  * The result is the tagged hash of the whole message, in a new allocation.
  * The function restores the stack pointer and returns a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link ptr cap : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The known words with the slice of the message. -/
local notation "sliced" => (120, 8, ptr) :: (136, 8, cap) :: (128, 8, word msg.length) ::
  located link q o v kind i start

/-- A store to the frame that also keeps the slice of the buffer. -/
private theorem keepBuffer {pc w : Word} {r : Nat → Word} {l : Fields} {m : Memory}
    (h : Seat writerAssert p H ⟨sp, depth, 280⟩ g I start area o l cost msg m)
    (buffer : GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg m)
    (linked : Linked p I start (here, btcdRV64TaprootSignatureHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 280) (fits : Within [(off, 8)] area) (slot : Slot 280 (word off) 8)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, 280⟩ g I start area o ((off, 8, w) :: l) cost
      msg q → GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg q →
      Text.Mapped here btcdRV64TaprootSignatureHash q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + 8 ≤ 280 := by decide) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have frame := h.locals.frame
  have away : ∀ r ∈ [(off, 8)], r.1 + r.2 ≤ 280 := by simpa using inner
  exact ⟨frame.grant slot, run _ next (buffer.after (h.locals.stored off 8 w inner)
    (buffer.head.parts (rs := [(off, 8)]) frame away)
    (buffer.data.parts (rs := [(off, 8)]) frame away)) (linked.now next.locals.frame)⟩

/-- The function passes the bytes of the buffer to TaggedHash. -/
private theorem passMessage (h : At (here + 1270) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0)
    (buffer : GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg s.mem) :
    CheckedArrives p s fun u =>
      At btcdRV64TaggedHashBase sliced cost size msg u ∧
        GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg u.mem ∧ u.regs 1 = here + 1358 ∧
        u.regs 10 = btcdRV64TapSighashTextBase ∧ u.regs 11 = 10 ∧ u.regs 12 = 10 ∧
        u.regs 13 = sp + 120 ∧ u.regs 14 = 1 ∧ u.regs 15 = 1 := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  have base := buffer.holds.base
  have len := buffer.holds.size
  have room := buffer.holds.room
  have unread := buffer.holds.unread
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, cell, len, unread]
  have entry (off : Nat) (fits : off + 8 ≤ 40) (even : off % 8 = 0) :
      DataAccess p.readable (o + word off) 8 := by
    refine ⟨?_, buffer.head.read.field off 8 fits⟩
    have := buffer.aligned
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine ⟨h.get (by decide), entry 8 (by decide) rfl, entry 24 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  simp only [h.stack, base, room]
  rw [show word msg.length - 0 = word msg.length from BitVec.sub_zero _]
  refine ⟨entry 16 (by decide) rfl, ⟨buffer.aligned, by
    simpa [word] using buffer.head.read.field 0 8 (by decide)⟩,
    keepBuffer h.seat buffer env.code 128 (of_decide_eq_true rfl) (by decide) (by decide)
      fun q0 seat buffer text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  rw [show cap - 0 = cap from BitVec.sub_zero _]
  refine keepBuffer seat buffer env.code 136 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q1 seat buffer text => ?_
  rv_window text ex
  simp only [h.stack]
  rw [show ptr + (0 &&& (0 - cap).sshiftRight 63) = ptr by simp]
  refine keepBuffer seat buffer env.code 120 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q2 seat buffer text => ?_
  rv_window text ex
  have tag := env.constants (btcdRV64TapSighashTagBase, btcdRV64TapSighashTag) (by simp [constants])
  have loaded := tag.now seat.locals.frame
  dsimp only at loaded
  have w0 : readLE q2 btcdRV64TapSighashTagBase 8 = btcdRV64TapSighashTextBase := by
    simpa using (Text.readText (by decide) loaded 0 8 (by decide)).trans (by decide +kernel)
  have w1 : readLE q2 (btcdRV64TapSighashTagBase + 8) 8 = 10 :=
    (Text.readText (by decide) loaded 8 8 (by decide)).trans (by decide +kernel)
  have w2 : readLE q2 (btcdRV64TapSighashTagBase + 16) 8 = 10 :=
    (Text.readText (by decide) loaded 16 8 (by decide)).trans (by decide +kernel)
  rw [show here + (7922988#64 + -1268) = btcdRV64TapSighashTagBase by decide,
    show here + (7922996#64 + -1268) = btcdRV64TapSighashTagBase + 8 by decide,
    show here + (7923004#64 + -1268) = btcdRV64TapSighashTagBase + 16 by decide, w0, w1, w2]
  refine ⟨⟨by decide, by simpa using tag.1.field 0 8 (by decide)⟩,
    ⟨by decide, tag.1.field 8 8 (by decide)⟩, ⟨by decide, tag.1.field 16 8 (by decide)⟩, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, buffer, rfl, rfl, rfl, rfl, ?_, rfl,
    rfl⟩
  exact congrArg (· + 120) h.stack

/-- The function returns the hash as a slice, with a nil error. -/
private theorem leave {d : Word} (h : At (here + 1358) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = d)
    (read : Span p.readable d 32) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u =>
      u.pc = link ∧ u.regs 2 = sp + 192 ∧ u.regs 27 = g ∧ u.regs 10 = d ∧ u.regs 11 = 32 ∧
        u.regs 12 = 32 ∧ u.regs 13 = 0 ∧ u.regs 14 = 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have saved : readLE s.mem sp 8 = link := by
    simpa [word] using h.know (0, 8, _) (by field_mem)
  have base : DataAccess p.readable sp 8 := by
    simpa [word] using h.get (q := word 0) (k := 8) (by decide)
  rv_window text ex
  simp only [h.stack, saved, arg]
  exact ⟨⟨Nat.mod_one _, by simpa using read.field 0 1 (by decide)⟩, base, even, trivial, h.thread,
    trivial, trivial⟩

/-- The result is the tagged hash of the message. -/
theorem Stage.finish (h : At (here + 1270) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0)
    (small : size ≤ most) (room : cost + fee ≤ H.room start) (even : link &&& ~~~1 = link)
    (next : ∀ t d, t.pc = link ∧ t.regs 2 = sp + 192 ∧ t.regs 27 = g → t.regs 10 = d →
      t.regs 11 = 32 → t.regs 12 = 32 → t.regs 13 = 0 → t.regs 14 = 0 →
      GoOwned p H ⟨sp, depth, 280⟩ I d 32 t.mem → (∀ j, j < 32 → ¬H.live start (d + word j)) →
      ShaReply.argument t.mem d 32 = Secp256k1.taggedHash "TapSighash" msg →
      GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area fields (cost + fee) t.mem →
      Served p lib post t) : Served p lib post s := by
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  refine .block (passMessage h env none buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12, t13, t14, _⟩ => ?_
  have frame := ht.seat.locals.frame
  have stack := ht.stack
  have a0 : readLE t.mem (sp + 120) 8 = ptr := ht.know (120, 8, _) (by field_mem)
  have a1 : readLE t.mem (sp + 120 + 8) 8 = word msg.length := by
    rw [BitVec.add_assoc]
    exact ht.know (128, 8, _) (by field_mem)
  have a2 : readLE t.mem (sp + 120 + 16) 8 = cap := by
    rw [BitVec.add_assoc]
    exact ht.know (136, 8, _) (by field_mem)
  have short := ht.short
  have fits := buffer.holds.fits
  have text := env.constants (btcdRV64TapSighashTextBase, btcdRV64TapSighashText)
    (by simp [constants])
  refine Served.bind (env.tagged I start "TapSighash" msg t (fun _ => id) (fun _ _ => rfl)
    (ht.enter (code := btcdRV64TaggedHash) (env.texts _ (by simp [texts])) env.deep (by decide)
      t1 (by decide)) (.of_text text (by decide +kernel) rfl (by decide) t10 ⟨t11, t12⟩ t14
        ⟨by rw [t13]; exact (ht.get (q := 120) (k := 8) (by decide)).1, by
          rw [t13, a2]
          exact buffer.holds.small.trans (by decide)⟩
        ⟨?_, by rw [t13]; exact a1, by rw [t13, a2]; exact fits, ?_,
          by rw [t13, a0]; exact buffer.holds.bytes⟩) (by omega) (ht.room room))
    fun u ⟨ret, new, hash, effect⟩ => ?_
  · rw [stack, t13]
    exact .slot frame env.deep (by decide) (by decide : 120 + 24 ≤ 280)
  · rw [stack, t13, a0]
    exact (Source.owned { buffer.data with
      read := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.read.2 j (by omega)⟩
      write := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.write.2 j (by omega)⟩
      safe := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.safe.2 j (by omega)⟩
      off := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.off.2 j (by omega)⟩
      apart := fun x mem => fits.trans (buffer.data.apart x mem) }).enter frame env.deep
        (by decide : 56 ≤ 280)
  rw [stack] at effect
  have own : GoOwned p H ⟨sp, depth, 280⟩ I (u.regs 10) 32 u.mem := new.owned frame
  have grown := ht.seat.locals.effect.grown
  have hu : At (here + 1358) fields (cost + fee) size msg u :=
    ⟨ret.1.trans t1, ret.2.1.trans stack, ret.2.2.trans ht.thread,
      (ht.seat.step (rs := [(8, 48)]) effect (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(8, 48)], r.1 + r.2 ≤ 280; decide)).forget
          fun f mem => .tail _ (.tail _ (.tail _ mem)), short⟩
  refine Served.block (leave hu env rfl new.read even)
    fun w ⟨wpc, w2, w27, w10, w11, w12, w13, w14, wm⟩ => ?_
  exact next w _ ⟨wpc, w2, w27⟩ w10 w11 w12 w13 w14 (by rwa [wm])
    (fun j hj was => new.free j hj (grown.live _ was)) (by rwa [wm])
    (by rw [wm]; exact hu.seat.locals)

end BtcLean.Impl.ISA.RV64.Taproot
