import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCut
import BtcLean.Impl.ISA.X86.Chain.BtcdTxBaseSize
import BtcLean.Impl.ISA.X86.Chain.BtcdTxHash
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The id of a transaction with witnesses in btcd on x86-64

  Tx.Hash does not serialize a transaction again if it has the stored bytes. It cuts
  the marker, the flag and the witnesses out of them and hashes the rest.

  Checked claims:
  * `copy_four`: a move of four bytes copies them.
  * `leads_txHash_cut`: the hash of the rest is the id.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given TxAt BoxAt RawAt Fresh Now)
open BtcLean.Impl.ISA.RV64.Chain (covered_parts owned_bytes apart_bytes word_minus slice_mask)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {tx : Tx}
  {writes_ new : List (Word × Nat)} {cost k : Nat} {b o c pc fs : Word} {f g : Flags}
  {out : (Nat → Word) → Memory → Prop}

/-- A move of four bytes copies them. -/
theorem copy_four {m heap : Memory} {a b : Word} (h : readLE heap b 4 = readLE m a 4) :
    Copy m heap b a 4 := fun i lt => by
  rw [← Tokenizer.word, ← readLE_byte heap b (w := 4) (by decide) lt, h,
    readLE_byte m a (by decide) lt]

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash after the witnesses have been cut out. The message lies in a new
array at `n`. -/
theorem leads_txHash_end (rt : Runtime G) (msg : MessageLibrary G) {n : Word} {size : Nat}
    (st : HashState G S u start writes_ new cost k b o c tx r m) (room : HashRoom G u start b o c)
    (held : RV64.Go.Held G.base (u 4 + 18446744073709551368#64) m (n, size))
    (cells : Owned (reads G.p) (writes G.p) 8 (b + 8#64, 24))
    (enough : G.fee ≤ k) (small : size < 2 ^ 32)
    (at0 : r 0 = n) (at9 : r 9 = BitVec.ofNat 64 size)
    (shown : Shown (reads G.p) 1 (n, size))
    (far : Away (n, size) [(u 4 + 18446744073709551368#64, 248)])
    (count : (Serialize.Codec.encode tx.body).length = size)
    (value : Symbolic.Bytes m n (Serialize.Codec.encode tx.body))
    (result : ∀ q heap, (∀ s ∈ new, Fresh G.base start heap [] s) →
      Stored b o c tx tx.txid q heap → out q heap) :
    Leads G.p G.lib ⟨0x77aa72#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  hash_resume rt room st
  replace now := now.hold held
  replace skirts := now.skirts
  xgo_run
  refine leads_have (fun heap => Message G S heap [(u 4 + 18446744073709551544#64, 32),
    (n, size)] (u 4 + 18446744073709551544#64) (Serialize.Codec.encode tx.body)) ?_
    fun value => ?_
  · refine .raw n _ ?_ ?_ ?_ (count ▸ small) (by region) (count ▸ shown) ?_
      (value.same count (by region))
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · simp only [readMemory, BitVec.add_assoc, addLiterals, count]
    · rw [count]
      region
  xgo_call msg.doubleHash _ _ _ _ _ [(u 4 + 18446744073709551544#64, 32), (n, size)]
    (Serialize.Codec.encode tx.body) with v heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap o tx.txid.bytes) (by xgo_hash hash with len)
    fun hash => ?_
  xgo_meet 0x77ab31 [1 ↦ b, 0 ↦ o] with w heap
  xgo_run
  xgo_return
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
  · simp only [readMemory]
  · exact hash.same len (by region)
  · simp only [readMemory]
  · simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash with the stored bytes of a transaction with witnesses. -/
theorem leads_txHash_cut (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (sizes : Linked G.p BtcdSizesAMD64.image m)
    (st : HashState G S u start writes_ new cost k b o c tx r m) (room : HashRoom G u start b o c)
    (box : BoxAt G.base S b tx) {cap : Nat}
    (raw : RawAt G.base S (b + 40#64) (Serialize.Codec.encode tx) cap) (at1 : r 1 = b)
    (enough : 2 * G.fee + 2 * tx.strippedSize ≤ k)
    (some : carries tx = true) (small : tx.strippedSize < 2 ^ 31)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G.base start heap [] s) →
      Stored b o c tx tx.txid q heap → out q heap) :
    Leads G.p G.lib ⟨0x77a8c8#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  have whole_room := room
  hash_resume rt room st
  obtain ⟨shown, cells, own, own', at_, -⟩ := box
  replace shown : Shown (reads G.p) 8 (b, 64) := shown
  replace cells : Owned (reads G.p) (writes G.p) 8 (b + 8#64, 24) := cells
  obtain ⟨text, -, len, space, fit, few⟩ := raw
  simp only [BitVec.add_assoc, addLiterals] at len space
  obtain ⟨a, mid, wit, t, la, lt, lm, whole, body⟩ := encode_parts some
  have size : tx.strippedSize = mid.length + 8 := by
    change (Serialize.Codec.encode tx.body).length = _
    rw [body]
    simp only [List.length_append]
    omega
  have total : (Serialize.Codec.encode tx).length = mid.length + wit.length + 10 := by
    rw [whole]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have type : Within S.I (0x9c8d00#64, 48) := types.byte.own
  have width : readLE S.start 0x9c8d00#64 8 = 1#64 := types.byte.read 0 8 1 (by decide)
  rw [size] at enough small
  xgo_run
  xgo_call leads_txBaseSize with q heap count
  rw [size] at count
  xgo_run
  xgo_call rt.makeSlice _ _ _ _ _ 1 0 (mid.length + 8) 1 with q heap ⟨fresh, mine, _⟩
  simp only [Nat.one_mul] at fresh mine now skirts
  rename_i clear
  simp only [Nat.one_mul] at clear
  -- The new array has three parts.
  have e_at : ∃ e, q 0 + BitVec.ofNat 64 (4 + mid.length) = e := ⟨_, rfl⟩
  obtain ⟨e, e_at⟩ := e_at
  have p1 : Part (q 0, 4) (q 0, mid.length + 8) := .head (by omega)
  have p2 : Part (q 0 + 4#64, mid.length) (q 0, mid.length + 8) :=
    Part.at_ (s := (q 0, mid.length + 8)) 4#64 _ (by simp; omega)
  have p3 : Part (e, 4) (q 0, mid.length + 8) := by
    rw [← e_at]
    refine Part.at_ (s := (q 0, mid.length + 8)) _ _ ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega
  have parts : ∀ p ∈ [(q 0, 4), (q 0 + 4#64, mid.length), (e, 4)],
      Part p (q 0, mid.length + 8) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p1, p2, p3⟩
  have now := now.less (d := G.deep) (k' := G.fee) (covered_parts parts)
    (covered_parts (List.forall_mem_cons.mpr ⟨Part.refl, parts⟩))
    (fun _ mem => ⟨_, mem, .refl⟩) le_rfl (by omega)
  simp only [List.cons_append, List.nil_append] at now
  replace now := now.input own'
  replace skirts := now.skirts
  have capacity : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : (BitVec.ofNat 64 (mid.length + 8)).toNat = mid.length + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have m1 := owned_bytes mine 0 4 (by omega)
  have m2 := owned_bytes mine 4 mid.length (by omega)
  have m3 := owned_bytes mine (4 + mid.length) 4 (by omega)
  have c1 : Away _ _ := fun s mem => (clear s mem).mono p1
  have c2 : Away _ _ := fun s mem => (clear s mem).mono p2
  have c3 : Away _ _ := fun s mem => (clear s mem).mono p3
  have a12 := apart_bytes (a := q 0) (i := 4) (j := 4) (k := mid.length) (by omega) le_rfl
  have a13 := apart_bytes (a := q 0) (i := 4) (j := 4 + mid.length) (k := 4) (by omega) (by omega)
  have a23 := apart_bytes (a := q 0 + 4#64) (i := mid.length) (j := mid.length) (k := 4)
    (by omega) le_rfl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add 4 mid.length] at a23
  rw [BitVec.add_zero] at m1
  rw [e_at] at m3 a13 a23
  xgo_run
  rw [capacity, ite_eq_right (by omega)]
  xgo_run
  rw [base, ite_eq_right (by omega)]
  rw [whole] at text
  generalize data : readLE S.start (b + 40#64) 8 = d at text ⊢
  have t1 := text.left
  have t2 := text.right.right.left
  have t3 := text.right.right.right.right
  simp only [la, List.length_cons, List.length_nil, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd] at t2 t3
  have s1 : Shown (reads G.p) 1 _ := t1.shown
  have s2 : Shown (reads G.p) 1 _ := t2.shown
  have s3 : Shown (reads G.p) 1 _ := t3.shown
  have o1 := t1.own
  have o2 := t2.own
  have o3 := t3.own
  rw [la] at s1 o1
  rw [lt] at s3 o3
  replace now := now.input o1
  replace now := now.input o2
  replace now := now.input o3
  replace skirts := now.skirts
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (q 0) a)
    ((t1.bytes fun _ _ => rfl).copy la.le (copy_four (by
      simp only [readMemory, BitVec.ushiftRight_zero, readLE_half]))) fun b1 => ?_
  have six : (BitVec.ofNat 64 (mid.length + 6)).toNat = mid.length + 6 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have minus2 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551614#64 =
      BitVec.ofNat 64 (mid.length + 6) := word_minus (mid.length + 6) (k := 2) (by norm_num)
  have minus4 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551612#64 =
      BitVec.ofNat 64 (mid.length + 4) := word_minus (mid.length + 4) (k := 4) (by norm_num)
  have minus8 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551608#64 =
      BitVec.ofNat 64 mid.length := word_minus mid.length (k := 8) (by norm_num)
  rw [minus2, capacity, six, ite_eq_right (by omega)]
  xgo_run
  rw [six, ite_eq_right (by omega)]
  xgo_run
  have four : (BitVec.ofNat 64 (mid.length + 4)).toNat = mid.length + 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ones := slice_mask few (k := 6) (l := 18446744073709551610) (by omega) (by norm_num)
    (BitVec.allOnes 64)
  rw [BitVec.and_allOnes, BitVec.zero_sub] at ones
  have mask : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.allOnes 64) &&& 6#32) = 6#64 := by
    decide
  rw [ones, mask, minus8, minus4, base, four, ite_eq_left (by omega), BitVec.add_comm 6#64 d]
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (d + 6#64) mid)
    (t2.bytes (now.stores (by region)).world.still) fun source => ?_
  xgo_call rt.memmove _ _ _ _ _ mid.length with v heap copy
  have b2 : Symbolic.Bytes heap (q 0 + 4#64) mid := source.copy le_rfl copy
  replace b1 := b1.same (heap := heap) la (by region)
  clear source copy
  xgo_run
  have length : (Serialize.Codec.encode tx).length = 6 + mid.length + wit.length + 4 := by omega
  have minusL : BitVec.ofNat 64 (Serialize.Codec.encode tx).length + 18446744073709551612#64 =
      BitVec.ofNat 64 (6 + mid.length + wit.length) := by
    rw [length]
    exact word_minus _ (k := 4) (by norm_num)
  have n1 : (BitVec.ofNat 64 (Serialize.Codec.encode tx).length).toNat =
      (Serialize.Codec.encode tx).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have n2 : (BitVec.ofNat 64 (6 + mid.length + wit.length)).toNat =
      6 + mid.length + wit.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [minusL, n1, n2, ite_eq_right (by omega)]
  xgo_run
  have plus4 : BitVec.ofNat 64 (mid.length + 4) + 4#64 = BitVec.ofNat 64 (mid.length + 8) :=
    (BitVec.ofNat_add _ 4).symm
  rw [plus4, base, ite_eq_right (by omega)]
  xgo_run 786
  have to_e : q 0 + BitVec.ofNat 64 (mid.length + 4) = e := by rw [← e_at, Nat.add_comm]
  rw [minusL, to_e] at code ⊢
  refine leads_have (fun heap => Symbolic.Bytes heap (q 0) (Serialize.Codec.encode tx.body)) ?_
    fun value => ?_
  · rw [body]
    refine (b1.same la (by region)).append (.append ?_ ?_)
    · rw [la]
      exact b2.same rfl (by region)
    · rw [la, BitVec.add_assoc, ← BitVec.ofNat_add, e_at]
      refine (t3.bytes fun _ _ => rfl).copy lt.le (copy_four ?_)
      simp only [readMemory, BitVec.ushiftRight_zero, readLE_half]
  refine leads_txHash_end (S := S) rt msg (n := q 0) (size := mid.length + 8) (k := G.fee) ?_
    whole_room ?_ cells le_rfl (by omega) (by xtx_fact) (by xtx_fact) mine.toShown (by region) size
    (value.same size (by region)) result
  · refine ⟨?_, code, by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
    exact (now.stores (by region)).less (by region) (by region) (fun _ mem => ⟨_, mem, .refl⟩)
      le_rfl (by omega)
  · exact ((now.stores (by region)).held _ (by simp))

end BtcLean.Impl.ISA.X86.Chain
