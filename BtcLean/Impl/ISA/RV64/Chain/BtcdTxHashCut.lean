import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHash
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The id of a transaction with witnesses in btcd on RV64

  Tx.Hash does not serialize a transaction again if it has the stored bytes. It cuts
  the marker, the flag and the witnesses out of them and hashes the rest.

  Checked claims:
  * `leads_txHash_cut`: the hash of the rest is the id.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {tx : Tx}
  {writes new : List (Word × Nat)} {cost k : Nat} {b o f pc : Word}
  {out : (Nat → Word) → Memory → Prop}

/-- The parts of a range take its place in a list. -/
theorem covered_parts {x : Word × Nat} {ps l : List (Word × Nat)} (parts : ∀ p ∈ ps, Part p x) :
    Covered (ps ++ l) (x :: l) := fun s mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨x, .head _, parts s mem⟩
  · exact ⟨s, .tail _ mem, .refl⟩

/-- A part of a byte array can be used like the array. -/
theorem owned_bytes {read write : Word → Prop} {a : Word} {n : Nat}
    (own : Owned read write 1 (a, n)) (i j : Nat) (fit : i + j ≤ n) :
    Owned read write 1 (a + BitVec.ofNat 64 i, j) :=
  ⟨⟨Nat.mod_one _, own.read.field _ _ fit⟩, own.write.field _ _ fit⟩

/-- Two parts of a range behind each other. -/
theorem apart_bytes {a : Word} {i j k : Nat} (fit : j + k ≤ 2 ^ 64) (le : i ≤ j) :
    Apart (a, i) (a + BitVec.ofNat 64 j, k) := by
  intro x one two
  have one : (x - a).toNat < i := one
  have two : (x - (a + BitVec.ofNat 64 j)).toNat < k := two
  have := a.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
  omega

/-- Subtraction of a small number, as the code writes it. -/
theorem word_minus (n : Nat) {k l : Nat} (h : k + l = 2 ^ 64) :
    BitVec.ofNat 64 (n + k) + BitVec.ofNat 64 l = BitVec.ofNat 64 n := by
  rw [← BitVec.ofNat_add, Nat.add_assoc, h, BitVec.ofNat_add]
  simp

/-- Go computes the start of a slice expression without a branch: the distance counts
only if the rest of the capacity is not empty. -/
theorem slice_mask {n k l : Nat} (small : n < 2 ^ 63) (lt : k < n) (h : k + l = 2 ^ 64)
    (x : Word) : BitVec.sshiftRight (0#64 - (BitVec.ofNat 64 n + BitVec.ofNat 64 l)) 63 &&& x =
      x := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  rw [word_minus j h]
  have ones : BitVec.sshiftRight (0#64 - BitVec.ofNat 64 j) 63 = BitVec.allOnes 64 := by
    apply BitVec.eq_of_toInt_eq
    have large : (0#64 - BitVec.ofNat 64 j).toNat = 2 ^ 64 - j := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, large,
      BitVec.toInt_allOnes]
    split_ifs <;> omega
  rw [ones, BitVec.allOnes_and]

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash after the witnesses have been cut out. The message lies in a new
array at `n`. -/
theorem leads_txHash_end (rt : Runtime G) (msg : MessageLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    {n : Word} {size : Nat}
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551376#64) G.deep
      (hashRanges (u 2) b o) ((n, size) :: (b + 24#64, 8) :: (f, 1) :: hashRanges (u 2) b o) new
      k m)
    (room : HashRoom G (u 2) b o f) (cells : Owned G.p.readable G.p.writable 8 (b + 8#64, 24))
    (top : r 2 = u 2 + 18446744073709551376#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = b)
    (place : readLE m (u 2 + 18446744073709551600#64) 8 = o)
    (flag : readLE m (b + 24#64) 8 = f)
    (bit : readLE m f 1 = if carries tx then 1#64 else 0#64)
    (enough : G.fee ≤ k) (small : size < 2 ^ 32)
    (len : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 size)
    (data : readLE m (u 2 + 18446744073709551520#64) 8 = n)
    (shown : Shown G.p.readable 1 (n, size))
    (far : Away (n, size) [(u 2 + 18446744073709551376#64, 240)])
    (count : (Serialize.Codec.encode tx.body).length = size)
    (value : Symbolic.Bytes m n (Serialize.Codec.encode tx.body))
    (result : ∀ q heap, (∀ s ∈ new, Fresh G start heap [] s) → Stored b o f tx tx.txid q heap →
      out q heap) :
    Leads G.p G.lib ⟨0x2bb5e6#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  unfold hashRanges at now
  obtain ⟨frame, spill, obj, fa, sa, oa, ga⟩ := room
  have barrier := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  go_run
  refine leads_have (fun heap => Message G S heap [(u 2 + 18446744073709551552#64, 32),
    (n, size)] (u 2 + 18446744073709551552#64) (Serialize.Codec.encode tx.body)) ?_
    fun value => ?_
  · refine .raw n _ ?_ ?_ ?_ (count ▸ small) (by region) (count ▸ shown) ?_
      (value.same count (by region))
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · simp only [readMemory, BitVec.add_assoc, addLiterals, count]
    · rw [count]
      region
  go_call msg.doubleHash _ _ _ [(u 2 + 18446744073709551552#64, 32), (n, size)]
    (Serialize.Codec.encode tx.body) with v heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  go_run 780
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run
  go_meet 0x2bb6e4 [5 ↦ b, 10 ↦ o] with w heap
  go_run
  go_return
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
  · simp only [readMemory]
  · exact hash.same len (by region)
  · simp only [readMemory]
  · simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash with the stored bytes of a transaction with witnesses. -/
theorem leads_txHash_cut (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551376#64) G.deep
      (hashRanges (u 2) b o) ((b + 24#64, 8) :: (f, 1) :: hashRanges (u 2) b o) new k m)
    (room : HashRoom G (u 2) b o f) (box : BoxAt G S b tx) {cap : Nat}
    (raw : RawAt G S (b + 40#64) (Serialize.Codec.encode tx) cap)
    (top : r 2 = u 2 + 18446744073709551376#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = b) (at5 : r 5 = b)
    (place : readLE m (u 2 + 18446744073709551600#64) 8 = o)
    (flag : readLE m (b + 24#64) 8 = f)
    (bit : readLE m f 1 = if carries tx then 1#64 else 0#64)
    (enough : 2 * G.fee + 2 * tx.strippedSize ≤ k)
    (some : carries tx = true) (small : tx.strippedSize < 2 ^ 31)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G start heap [] s) → Stored b o f tx tx.txid q heap →
      out q heap) :
    Leads G.p G.lib ⟨0x2bb4d4#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  unfold hashRanges at now
  obtain ⟨frame, spill, obj, fa, sa, oa, ga⟩ := room
  have barrier := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  obtain ⟨shown, cells, own, own', at_, -⟩ := box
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
  have type : Within S.I (0x4b21e0#64, 48) := types.byte.own
  have width : readLE S.start 0x4b21e0#64 8 = 1#64 := types.byte.read 0 8 1 (by decide)
  rw [size] at enough small
  go_run
  go_call leads_txBaseSize with q heap count
  rw [size] at count
  go_run
  go_call rt.makeSlice _ _ _ 1 0 (mid.length + 8) 1 with q heap ⟨fresh, mine, _⟩
  simp only [Nat.one_mul] at fresh mine now skirts
  rename_i clear
  simp only [Nat.one_mul] at clear
  -- The new array has three parts.
  have e_at : ∃ e, q 10 + BitVec.ofNat 64 (4 + mid.length) = e := ⟨_, rfl⟩
  obtain ⟨e, e_at⟩ := e_at
  have p1 : Part (q 10, 4) (q 10, mid.length + 8) := .head (by omega)
  have p2 : Part (q 10 + 4#64, mid.length) (q 10, mid.length + 8) :=
    Part.at_ (s := (q 10, mid.length + 8)) 4#64 _ (by simp; omega)
  have p3 : Part (e, 4) (q 10, mid.length + 8) := by
    rw [← e_at]
    refine Part.at_ (s := (q 10, mid.length + 8)) _ _ ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega
  have parts : ∀ p ∈ [(q 10, 4), (q 10 + 4#64, mid.length), (e, 4)],
      Part p (q 10, mid.length + 8) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p1, p2, p3⟩
  have now := now.less (d := G.deep) (k' := G.fee) (covered_parts parts)
    (covered_parts (List.forall_mem_cons.mpr ⟨Part.refl, parts⟩))
    (fun _ mem => ⟨_, mem, .refl⟩) le_rfl (by omega)
  simp only [List.cons_append, List.nil_append] at now
  replace skirts := now.skirts
  go_hold own'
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
  have a12 := apart_bytes (a := q 10) (i := 4) (j := 4) (k := mid.length) (by omega) le_rfl
  have a13 := apart_bytes (a := q 10) (i := 4) (j := 4 + mid.length) (k := 4) (by omega) (by omega)
  have a23 := apart_bytes (a := q 10 + 4#64) (i := mid.length) (j := mid.length) (k := 4)
    (by omega) le_rfl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add 4 mid.length] at a23
  rw [BitVec.add_zero] at m1
  rw [e_at] at m3 a13 a23
  go_run
  rw [capacity, ite_eq_right (by omega)]
  go_run
  rw [base, ite_eq_left (by omega)]
  go_run
  rw [whole] at text
  generalize data : readLE S.start (b + 40#64) 8 = d at text ⊢
  have t1 := text.left
  have t2 := text.right.right.left
  have t3 := text.right.right.right.right
  simp only [la, List.length_cons, List.length_nil, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd] at t2 t3
  have s1 := t1.shown
  have s2 := t2.shown
  have s3 := t3.shown
  have o1 := t1.own
  have o2 := t2.own
  have o3 := t3.own
  rw [la] at s1 o1
  rw [lt] at s3 o3
  go_hold o1
  go_hold o2
  go_hold o3
  refine leads_have (fun heap => Symbolic.Bytes heap d a)
    (t1.bytes (now.stores (by region)).world.still) fun source => ?_
  go_call rt.memmove _ _ _ 4 with v heap copy
  replace b1 : Symbolic.Bytes heap (q 10) a := source.copy la.le copy
  clear source copy
  go_run
  have six : (BitVec.ofNat 64 (mid.length + 6)).toNat = mid.length + 6 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have minus2 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551614#64 =
      BitVec.ofNat 64 (mid.length + 6) := word_minus (mid.length + 6) (k := 2) (by norm_num)
  have minus4 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551612#64 =
      BitVec.ofNat 64 (mid.length + 4) := word_minus (mid.length + 4) (k := 4) (by norm_num)
  have minus8 : BitVec.ofNat 64 (mid.length + 8) + 18446744073709551608#64 =
      BitVec.ofNat 64 mid.length := word_minus mid.length (k := 8) (by norm_num)
  rw [minus2, capacity, six, ite_eq_right (by omega)]
  go_run
  rw [six, ite_eq_right (by omega)]
  go_run
  have four : (BitVec.ofNat 64 (mid.length + 4)).toNat = mid.length + 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [slice_mask few (k := 6) (by omega) (by norm_num), minus8, minus4, base, four,
    ite_eq_right (by omega), BitVec.add_comm 6#64 d]
  go_run
  refine leads_have (fun heap => Symbolic.Bytes heap (d + 6#64) mid)
    (t2.bytes (now.stores (by region)).world.still) fun source => ?_
  go_call rt.memmove _ _ _ mid.length with v heap copy
  have b2 : Symbolic.Bytes heap (q 10 + 4#64) mid := source.copy le_rfl copy
  replace b1 := b1.same (heap := heap) la (by region)
  clear source copy
  go_run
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
  go_run
  have plus4 : BitVec.ofNat 64 (mid.length + 4) + 4#64 = BitVec.ofNat 64 (mid.length + 8) :=
    (BitVec.ofNat_add _ 4).symm
  have to_e : q 10 + BitVec.ofNat 64 (mid.length + 4) = e := by rw [← e_at, Nat.add_comm]
  rw [plus4, base, ite_eq_right (by omega), BitVec.add_comm (BitVec.ofNat 64 _) d]
  go_run
  rw [to_e]
  refine leads_have (fun heap => Symbolic.Bytes heap (d + BitVec.ofNat 64
    (6 + mid.length + wit.length)) t) (t3.bytes (now.stores (by region)).world.still)
    fun source => ?_
  go_call rt.memmove _ _ _ 4 with v heap copy
  replace source := source.copy lt.le copy
  replace b1 := b1.same (heap := heap) la (by region)
  replace b2 := b2.same (heap := heap) rfl (by region)
  clear copy
  have value : Symbolic.Bytes heap (q 10) (Serialize.Codec.encode tx.body) := by
    rw [body]
    refine b1.append (.append ?_ ?_)
    · rw [la]
      exact b2
    · rw [la, BitVec.add_assoc, ← BitVec.ofNat_add, e_at]
      exact source
  exact leads_txHash_end rt msg jumps code (n := q 10) (size := mid.length + 8) (k := G.fee)
    ((now.stores (by region)).less (by region) (by region) (fun _ mem => ⟨_, mem, .refl⟩) le_rfl
      (by omega)) ⟨frame, spill, obj, fa, sa, oa, ga⟩ cells (by tx_fact) (by tx_fact) thread' link
    (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) le_rfl (by omega)
    (by tx_fact) (by tx_fact) mine.toShown (by region) size (value.same size (by region)) result

end BtcLean.Impl.ISA.RV64.Chain
