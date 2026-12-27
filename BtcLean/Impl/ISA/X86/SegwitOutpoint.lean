import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.X86.SegwitHashes
import BtcLean.Impl.ISA.X86.SegwitStores
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The signed outpoint in the btcd BIP143 serializer on x86-64

  The serializer finds the record of the signed input in the table of inputs.
  It writes the transaction id from the record and the output index from a new
  object.

  Checked claims:
  * The appended bytes are the encoding of the signed outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.input TxRead.count TxRead.entry)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a b q src : Word}
  {link : Word × Word}
  {depth e fee cost size i n cap : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg input : List UInt8} {l : Fields} {s t : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The serializer appends the contents of one of its own objects. -/
theorem Stage.emit (h : Stage' a l cost size msg s) (env : Env p lib H depth I start e fee v raw i)
    (own : Own p H sp d depth I first q n s.mem) (fits : input.length ≤ n)
    (bytes : ShaReply.argument s.mem q (word input.length) = input)
    (sends : CheckedArrives p s fun u => Enters btcdAMD64ShaWriteBase b sp g s.mem u ∧
      Sends d q input.length cap u) (enough : input.length ≤ cap)
    (canonical : b.toNat < 2 ^ 47) (small : size + input.length < 2 ^ 61)
    (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Stage' b l cost (size + input.length) (msg ++ input) t → Served p lib post t)
    (legal : cap < 2 ^ 63 := by decide) : Served p lib post s := by
  refine .block sends fun u ⟨at_, args⟩ => ?_
  have part {P : Word → Prop} (span : Span P q n) : Span P q input.length :=
    ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩
  exact h.write env.sha env.deep env.append rfl at_ args canonical enough
    ⟨part own.1.read, part own.1.safe, part own.1.off⟩
    (fun j hj => own.2.1.flip j (by omega)) bytes small avoid next legal

/-- The serializer appends a slice of its inputs. -/
theorem Stage.slice (h : Stage' a l cost size msg s) (env : Env p lib H depth I start e fee v raw i)
    (sends : CheckedArrives p s fun u => Enters btcdAMD64ShaWriteBase b sp g s.mem u ∧
      Sends d src input.length cap u) (enough : input.length ≤ cap)
    (read : Span p.readable src input.length) (span : Span I src input.length)
    (bytes : ShaReply.argument start src (word input.length) = input) (canonical : b.toNat < 2 ^ 47)
    (small : size + input.length < 2 ^ 61) (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Stage' b l cost (size + input.length) (msg ++ input) t → Served p lib post t)
    (legal : cap < 2 ^ 63 := by decide) : Served p lib post s := by
  refine .block sends fun u ⟨at_, args⟩ => ?_
  obtain ⟨source, apart⟩ := h.input read span
  refine h.write env.sha env.deep env.append rfl at_ args canonical enough source apart ?_ small
    avoid next legal
  have fits : (word input.length).toNat = input.length := Nat.mod_eq_of_lt (by omega)
  exact (h.seat.frame.argument (by rwa [fits])).trans bytes

/-- The scratch object after a store of a word. -/
theorem stored4 (m : Memory) (q : Word) {x : Word} {w : UInt32}
    (same : x.truncate 32 = w.toBitVec) :
    ShaReply.argument (storeLE 4 m q x) q 4 = Codec.encode w := by
  refine SerializerWord.read32 ?_
  rw [RV64.slot_four, ← same]
  bv_decide

/-- The serializer finds the record of the signed input. -/
private theorem Stage.locate (h : Stage' (here + 394) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    (next : ∀ t, Stage' (here + 438) ((96, 8, row start v i) :: base link tab d o z v) cost
      size msg t → t.regs 3 = row start v i → Served p lib post t) : Served p lib post s := by
  have frame := h.seat.frame
  have table := env.header 8 8 (by decide)
  have count := env.header 16 8 (by decide)
  have tableAt := frame.read table.2
  have countAt := frame.read count.2
  have shift : v.index <<< 3 = word (8 * i) := by
    rw [env.index.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have slot := env.tx.ins.field (8 * i) 8 (by have := env.index.2; omega)
  have small : i < 2 ^ 61 := by have := env.tx.ins.1; have := env.index.2; omega
  have rowAt : readLE s.mem (readLE s.mem (v.tx + 8) 8 + v.index <<< 3) 8 = row start v i := by
    rw [shift, show readLE s.mem (v.tx + 8) 8 = _ from tableAt]
    exact frame.read (slot.mono fun _ h => h.2)
  refine .block (loadRow h.seat env.code env.user h.run
    (h.seat.holds (104, 8, v.tx) (by field_mem)) (h.seat.holds (80, 8, v.index) (by field_mem))
    table.1 count.1 ?_ ?_ rowAt) fun t ⟨tr, t3, tm⟩ => next t ?_ t3
  · rw [shift, show readLE s.mem (v.tx + 8) 8 = _ from tableAt]
    exact env.user.read (slot.mono fun _ h => h.1)
  · rw [show readLE s.mem (v.tx + 16) 8 = _ from countAt, env.index.1, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    have lt := env.index.2
    rwa [TxRead.count, BitVec.add_assoc] at lt
  exact h.put 96 8 _ _ tm (of_decide_eq_true rfl) (by decide)
    (by rw [tm]; exact Scan.read_eight _ _ _) tr

/-- The serializer appends the signed outpoint. -/
theorem Stage.outpoint (h : Stage' (here + 394) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 36 < 2 ^ 61)
    (room : cost + H.charge 4 ≤ H.room first)
    (next : ∀ t, Stage' (here + 529) ((96, 8, row start v i) :: base link tab d o z v)
      (cost + H.charge 4) (size + 36)
      (msg ++ Codec.encode (TxRead.input start (row start v i)).prevout) t → Served p lib post t) :
    Served p lib post s := by
  refine h.locate env fun t ht t3 => ?_
  have tabAt := ht.seat.holds (192, 8, tab) (by field_mem)
  have sinkAt := ht.seat.holds (200, 8, d) (by field_mem)
  have record := (env.tx.input i env.index.2).field 0 32 (by decide)
  rw [show TxRead.entry start (v.tx + 8) i + BitVec.ofNat 64 0 = row start v i from
    BitVec.add_zero _] at record
  have sends := sendTxid ht.seat env.code env.user env.push ht.run tabAt sinkAt
    (by
      have one := (record.mono fun _ h => h.1).field 0 1 (by decide)
      rw [show row start v i + BitVec.ofNat 64 0 = row start v i from BitVec.add_zero _] at one
      rw [t3]
      exact env.user.read one)
  rw [t3] at sends
  have len : (ShaReply.argument start (row start v i) 32).length = 32 := by simp [ShaReply.argument]
  refine ht.slice env (input := ShaReply.argument start (row start v i) 32) (by rwa [len])
    (by rw [len]) (by rw [len]; exact record.mono fun _ h => h.1)
    (by rw [len]; exact record.mono fun _ h => h.2) (by rw [len]; rfl) (by decide)
    (by rw [len]; omega) (of_decide_eq_true rfl) fun u hu => ?_
  rw [len] at hu
  refine hu.ask env .four (askVout hu.seat env.code env.user env.push hu.run) (by decide) room
    (of_decide_eq_true rfl) fun w q w0 own clear _ hw => ?_
  have vout := env.field 32 4 (by decide)
  have rowAt := hw.seat.holds (96, 8, row start v i) (by field_mem)
  refine .block (storeVout hw.seat env.code env.user hw.run rowAt vout.1
    (by rw [w0]; exact env.user.write own.1.write)) fun x ⟨xr, x0, xm⟩ => ?_
  rw [w0] at x0 xm
  have writes : Changes [(q, 4)] w.mem x.mem := by
    rw [xm]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have hx := hw.object own writes clear xr (of_decide_eq_true rfl)
  have sends := sendVout hx.seat env.code env.user env.push hx.run
    (hx.seat.holds (192, 8, tab) (by field_mem)) (hx.seat.holds (200, 8, d) (by field_mem))
  rw [x0] at sends
  let vout' := (TxRead.input start (row start v i)).prevout.vout
  have value : ShaReply.argument x.mem q 4 = Codec.encode vout' := by
    rw [xm, show readLE w.mem (row start v i + 32) 4 = _ from hw.seat.frame.read vout.2]
    exact stored4 _ _ rfl
  have four : (Codec.encode vout').length = 4 := by rw [← value]; simp [ShaReply.argument]
  have done := (own.1.own (List.mem_singleton_self _) writes : GoEffect p writerAssert H sp _ 0 _ _)
  refine hx.emit env (own.after done.grown) (input := Codec.encode vout') (by rw [four]; decide)
    (by rw [four]; exact value) (by rw [four]; exact sends) (by rw [four]) (by decide)
    (by rw [four]; omega) (of_decide_eq_true rfl) fun y hy => next y ?_
  rw [four, List.append_assoc] at hy
  exact hy

end BtcLean.Impl.ISA.X86.Segwit
