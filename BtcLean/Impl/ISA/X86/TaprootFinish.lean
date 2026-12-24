import BtcLean.Impl.ISA.X86.TaprootExtension

/-!
  # The tagged hash and the return of the btcd BIP341 signature hash on x86-64

  At the end the function takes the bytes of its buffer as a slice. It passes
  the slice to TaggedHash and returns the 32 bytes of the result.

  Checked claims:
  * The result is the tagged hash of the whole message, in a new allocation.
  * The function restores the stack pointer and returns a nil error.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
private theorem keepBuffer {pc w fs : Word} {r : Nat → Word} {f : Flags} {l : Fields} {m : Memory}
    (user : Canonical p) (h : Seat writerAssert p H ⟨sp, depth, 272⟩ g I start area o l cost msg m)
    (buffer : GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg m)
    (linked : Linked p I start (here, btcdAMD64TaprootSignatureHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 272) (fits : Within [(off, 8)] area)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, 272⟩ g I start area o ((off, 8, w) :: l) cost
      msg q → GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg q →
      Mapped here btcdAMD64TaprootSignatureHash q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 8 ≤ 272 := by decide) :
    UserSpan p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have frame := h.locals.frame
  have away : ∀ r ∈ [(off, 8)], r.1 + r.2 ≤ 272 := by simpa using inner
  exact ⟨user.write (frame.held.high frame.held.write inner), run _ next
    (buffer.after (h.locals.stored off 8 w inner)
      (buffer.head.parts (rs := [(off, 8)]) frame away)
      (buffer.data.parts (rs := [(off, 8)]) frame away)) (linked.now next.locals.frame)⟩

/-- The function passes the bytes of the buffer to TaggedHash. -/
private theorem passMessage (h : At (Runs (here + 1768) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0)
    (buffer : GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg s.mem) :
    CheckedArrives p s fun u =>
      At (Calls btcdAMD64TaggedHashBase (here + 1893) sp g) sliced cost size msg u ∧
        GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg u.mem ∧
        u.regs 0 = btcdAMD64TapSighashTextBase ∧ u.regs 3 = 10 ∧ u.regs 1 = 10 ∧
        u.regs 7 = sp + 120 ∧ u.regs 6 = 1 ∧ u.regs 8 = 1 := by
  refine from_pc h.run.pc ?_
  have frame := h.seat.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  have base := buffer.holds.base
  have len := buffer.holds.size
  have room := buffer.holds.room
  have unread := buffer.holds.unread
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, cell, len, unread]
  have entry (off : Nat) (fits : off + 8 ≤ 40) : UserSpan p.readable (o + word off) 8 :=
    env.user.read (buffer.head.read.field off 8 fits)
  refine ⟨h.get env.user (by decide), entry 8 (by decide), entry 24 (by decide), ?_⟩
  rw [ite_eq_right (by
    simpa using fun zero => BitVec.eq_of_toNat_eq (by simpa [word] using zero.symm))]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, base, room]
  rw [show word msg.length - 0 = word msg.length from BitVec.sub_zero _]
  refine ⟨by simpa [word] using entry 0 (by decide), entry 16 (by decide),
    keepBuffer env.user h.seat buffer env.code 128 (of_decide_eq_true rfl) (by decide)
      fun q0 seat buffer text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  rw [show cap - 0 = cap from BitVec.sub_zero _]
  refine keepBuffer env.user seat buffer env.code 136 (of_decide_eq_true rfl) (by decide)
    fun q1 seat buffer text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  rw [show ptr + ((0 &&& (-cap).sshiftRight 63) + 0) = ptr by simp]
  refine keepBuffer env.user seat buffer env.code 120 (of_decide_eq_true rfl) (by decide)
    fun q2 seat buffer text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  have tag := env.constants (btcdAMD64TapSighashTagBase, btcdAMD64TapSighashTag)
    (by simp [constants])
  have loaded := tag.now seat.locals.frame
  dsimp only at loaded
  have w0 : readLE q2 btcdAMD64TapSighashTagBase 8 = btcdAMD64TapSighashTextBase := by
    simpa using (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 0 8 (by decide)).trans
      (by decide +kernel)
  have w1 : readLE q2 (btcdAMD64TapSighashTagBase + 8) 8 = 10 :=
    (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 8 8 (by decide)).trans
      (by decide +kernel)
  have w2 : readLE q2 (btcdAMD64TapSighashTagBase + 16) 8 = 10 :=
    (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 16 8 (by decide)).trans
      (by decide +kernel)
  have shape0 : here + (1850#64 + (7#64 + 8396031)) = btcdAMD64TapSighashTagBase := by decide
  have shape1 : here + (1850#64 + (7#64 + (7#64 + 8396032))) = btcdAMD64TapSighashTagBase + 8 := by
    decide
  have shape2 : here + (1850#64 + (7#64 + (7#64 + (7#64 + 8396033)))) =
      btcdAMD64TapSighashTagBase + 16 := by decide
  rw [shape0, shape1, shape2, w0, w1, w2]
  refine ⟨env.user.read (by simpa using tag.1.field 0 8 (by decide)),
    env.user.read (tag.1.field 8 8 (by decide)), env.user.read (tag.1.field 16 8 (by decide)),
    below env.user seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks seat env.push h.short (enters% run) (by decide),
    by
      exact buffer.after (pushed seat.locals.frame env.push) (fun _ no => by cases no)
        (fun _ no => by cases no), rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The function returns the hash as a slice, with a nil error. -/
private theorem leave {d : Word} (h : At (Runs (here + 1893) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = d)
    (read : Span p.readable d 32) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u =>
      Runs link (sp + 192) g u ∧ u.regs 0 = d ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 ∧ u.regs 7 = 0 ∧
        u.regs 6 = 0 ∧ u.mem = s.mem := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have saved : readLE s.mem (sp + 184) 8 = link := h.know (184, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, arg]
  exact ⟨env.user.read (by simpa using read.field 0 1 (by decide)),
    h.get env.user (q := 176) (by decide), h.get env.user (q := 184) (by decide),
    by erw [saved]; exact canonical, ⟨saved, rfl, run.thread, run.low, run.high⟩, trivial⟩

/-- The result is the tagged hash of the message. -/
theorem Stage.finish (h : At (Runs (here + 1768) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0)
    (small : size ≤ most) (room : cost + fee ≤ H.room start) (canonical : link.toNat < 2 ^ 47)
    (next : ∀ t d, Runs link (sp + 192) g t → t.regs 0 = d →
      t.regs 3 = 32 → t.regs 1 = 32 → t.regs 7 = 0 → t.regs 6 = 0 →
      GoOwned p H ⟨sp, depth, 272⟩ I d 32 t.mem → (∀ j, j < 32 → ¬H.live start (d + word j)) →
      ShaReply.argument t.mem d 32 = Secp256k1.taggedHash "TapSighash" msg →
      GoLocals writerAssert p H ⟨sp, depth, 272⟩ g I start start area fields (cost + fee) t.mem →
      Served p lib post t) : Served p lib post s := by
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  refine .block (passMessage h env none buffer)
    fun t ⟨ht, buffer, t0, t3, t1, t7, t6, t8⟩ => ?_
  have frame := ht.seat.locals.frame
  have aligned : (sp + 120).toNat % 8 = 0 := by
    have align := frame.aligned
    dsimp only at align
    rw [BitVec.toNat_add]
    change (_ + 120) % _ % 8 = 0
    omega
  have a0 : readLE t.mem (sp + 120) 8 = ptr := ht.know (120, 8, _) (by field_mem)
  have a1 : readLE t.mem (sp + 120 + 8) 8 = word msg.length := by
    rw [BitVec.add_assoc]
    exact ht.know (128, 8, _) (by field_mem)
  have a2 : readLE t.mem (sp + 120 + 16) 8 = cap := by
    rw [BitVec.add_assoc]
    exact ht.know (136, 8, _) (by field_mem)
  have short := ht.short
  have fits := buffer.holds.fits
  have text := env.constants (btcdAMD64TapSighashTextBase, btcdAMD64TapSighashText)
    (by simp [constants])
  refine (env.buffer.tagged I start msg t (ht.run.enter (code := btcdAMD64TaggedHash) frame
    (env.texts _ (by simp [texts])) env.deep (by decide)) t0 t3 t1
    (text.now frame) t6 t8 (by rw [t7]; exact aligned) ?_
    (by rw [t7]; exact a1) (by rw [t7, a2]; exact fits) ?_
    (by rw [t7, a0]; exact buffer.holds.bytes) (by omega) (ht.room room)).run
    fun u ⟨ret, read, write, free, live, hash, effect⟩ => ?_
  · rw [t7]
    exact ht.run.slot frame env.deep (by decide : 48 ≤ 120) (by decide : 120 + 24 ≤ 272)
  · rw [t7, a0]
    exact ht.run.source frame env.deep (by decide) (.owned { buffer.data with
      read := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.read.2 j (by omega)⟩
      write := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.write.2 j (by omega)⟩
      safe := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.safe.2 j (by omega)⟩
      off := ⟨by have := buffer.data.read.1; omega, fun j hj => buffer.data.off.2 j (by omega)⟩
      apart := fun x mem => fits.trans (buffer.data.apart x mem) })
  have own : GoOwned p H ⟨sp, depth, 272⟩ I (u.regs 0) 32 u.mem :=
    .fresh frame read write free live
  have grown := ht.seat.locals.effect.grown
  have hu : At (Runs (here + 1893) sp g) fields (cost + fee) size msg u :=
    ⟨ht.run.back ret, (ht.seat.step (rs := [(0, 48)])
      (ht.run.effect (qs := []) frame env.push effect)
      (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(0, 48)], r.1 + r.2 ≤ 272; decide)).forget
          fun f mem => .tail _ (.tail _ (.tail _ mem)), short⟩
  refine .block (leave hu env rfl read canonical)
    fun w ⟨run, w0, w3, w1, w7, w6, wm⟩ => ?_
  exact next w _ run w0 w3 w1 w7 w6 (by rwa [wm])
    (fun j hj was => free j hj (grown.live _ was)) (by rwa [wm]) (by rw [wm]; exact hu.seat.locals)

end BtcLean.Impl.ISA.X86.Taproot
