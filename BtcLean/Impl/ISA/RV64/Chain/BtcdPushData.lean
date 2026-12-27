import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # A data push of btcd's ScriptBuilder on RV64

  The method addData appends an opcode and the data to the script. Here the script is
  empty, the data has at most five bytes, and no opcode has the data as its number.

  Checked claims:
  * `leads_pushData`: the script is the length byte and the data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8}

/-- The bytes behind the first one. -/
private theorem owned_behind {read write : Word → Prop} {a : Word} {c : Nat}
    (own : Owned read write 1 (a, c)) (le : n + 1 ≤ c) : Owned read write 1 (a + 1#64, n) := by
  have near : ((1#64 : Word) - 0).toNat + n ≤ c := by
    change 1 + n ≤ c
    omega
  exact ⟨⟨Nat.mod_one _, span_of .add .base near own.read⟩, span_of .add .base near own.write⟩

/-- The first bytes. -/
private theorem owned_front {read write : Word → Prop} {a : Word} {c : Nat}
    (own : Owned read write 1 (a, c)) (le : n ≤ c) : Owned read write 1 (a, n) := by
  have near : ((0 : Word) - 0).toNat + n ≤ c := by
    change 0 + n ≤ c
    omega
  exact ⟨⟨Nat.mod_one _, span_of .base .base near own.read⟩, span_of .base .base near own.write⟩

set_option maxRecDepth 65536 in
/-- addData copies the data behind the length. The script lies at `e` now. -/
private theorem leads_pushCopy {cost : Nat} (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdBlockContextRV64.image heap)
    (length : bytes.length = n) (few : n ≤ 5) {e : Word} {c : Nat} (enough : n + 1 ≤ c)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 24), (r 10, 40), (d, 5)], cost, m⟩
      (r 2 + 18446744073709551504#64) G.deep
      [(e, c), (r 2 + 18446744073709551504#64, 112), (r 2 + 8#64, 24), (r 10, 40)]
      [(e, c), (r 2 + 18446744073709551504#64, 112), (r 2 + 8#64, 24), (r 10, 40), (r 11, n)] [] 0
      heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551504#64, 112))
    (away : Away (r 2 + 18446744073709551504#64, 112) [(r 2 + 8#64, 24), (r 10, 40), (r 11, n)])
    (clear : Away (e, c) [(r 2 + 18446744073709551504#64, 112), (r 2 + 8#64, 24), (r 10, 40),
      (r 11, n)])
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (array : Owned G.p.readable G.p.writable 1 (e, c))
    (fresh : Fresh G m heap [(d, 5)] (e, n + 1))
    (shown : Shown G.p.readable 1 (r 11, n)) (value : Symbolic.Bytes heap (r 11) bytes)
    (first : Symbolic.Bytes heap e [UInt8.ofNat n])
    (fine : readLE heap (r 10 + 24#64) 8 = 0#64) (top : q 2 = r 2 + 18446744073709551504#64)
    (thread : q 27 = G.thread) (at5 : q 5 = 1#64) (at6 : q 6 = e)
    (at7 : q 7 = BitVec.ofNat 64 (n + 1)) (at11 : q 11 = r 11) (at12 : q 12 = BitVec.ofNat 64 n)
    (back : readLE heap (r 2 + 18446744073709551504#64) 8 = r 1)
    (self : readLE heap (r 2 + 8#64) 8 = r 10) :
    Leads G.p G.lib ⟨0x2d2080#64, q, heap⟩ (Returned G ⟨btcdRV64PushDataBase, r, m⟩
      [(r 2 + 8#64, 24), (r 10, 40), (d, 5)] cost fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  go_run
  go_call rt.memmove _ _ _ n with q heap copy
  · exact owned_behind array enough
  have one : Symbolic.Bytes heap e [UInt8.ofNat n] :=
    Symbolic.Bytes.same (n := 1) first rfl (by region)
  have two : Symbolic.Bytes heap (e + 1#64) bytes :=
    Symbolic.Bytes.copy (Symbolic.Bytes.same value length (by region)) length.le copy
  have text : Symbolic.Bytes heap e (UInt8.ofNat n :: bytes) :=
    Symbolic.Bytes.append (xs := [_]) one two
  clear one two copy
  go_run
  go_meet 0x2d20c0 [6 ↦ e, 10 ↦ r 10] with q heap
  go_run
  go_return
  refine ⟨trivial, e, fresh.later ((now.stores (by region)).held _ (.head _)) (by region),
    owned_front array enough, ?_, ?_, ?_,
    Symbolic.Bytes.same text (by rw [List.length_cons, length]) (by region)⟩
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- addData appends the length and the data. -/
private theorem leads_pushTail (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdBlockContextRV64.image heap)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 24), (r 10, 40), (d, 5)], G.fee + 24, m⟩
      (r 2 + 18446744073709551504#64) G.deep
      [(r 2 + 18446744073709551504#64, 112), (r 2 + 8#64, 24), (r 10, 40), (d, 5)]
      [(r 2 + 18446744073709551504#64, 112), (r 2 + 8#64, 24), (r 10, 40), (d, 5), (r 11, n)] []
      (G.fee + 24) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551504#64, 112))
    (away : Away (r 2 + 18446744073709551504#64, 112)
      [(r 2 + 8#64, 24), (r 10, 40), (d, 5), (r 11, n)])
    (separate0 : Away (r 2 + 8#64, 24) [(r 10, 40), (d, 5), (r 11, n)])
    (separate1 : Away (r 10, 40) [(d, 5), (r 11, n)]) (separate2 : Away (d, 5) [(r 11, n)])
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (array : Owned G.p.readable G.p.writable 1 (d, 5))
    (shown : Shown G.p.readable 1 (r 11, n)) (value : Symbolic.Bytes heap (r 11) bytes)
    (at_ : BuilderAt heap (r 10) d 0 5) (top : q 2 = r 2 + 18446744073709551504#64)
    (thread : q 27 = G.thread) (at10 : q 10 = r 10) (at11 : q 11 = r 11)
    (at12 : q 12 = BitVec.ofNat 64 n)
    (back : readLE heap (r 2 + 18446744073709551504#64) 8 = r 1)
    (self : readLE heap (r 2 + 8#64) 8 = r 10) :
    Leads G.p G.lib ⟨0x2d1d62#64, q, heap⟩ (Returned G ⟨btcdRV64PushDataBase, r, m⟩
      [(r 2 + 8#64, 24), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  go_run
  rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;>
    omega)]
  go_run
  have needed : (1#64 + BitVec.ofNat 64 n).toNat = n + 1 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have sum : 1#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) := by
    rw [Nat.add_comm, BitVec.ofNat_add]
  rw [needed]
  have byte (heap : Memory) : Symbolic.Bytes (Btcd.RiscV.storeLE 1 heap d (BitVec.ofNat 64 n)) d
      [UInt8.ofNat n] := by
    intro i lt
    obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
    rw [BitVec.add_zero, Btcd.RiscV.storeLE, BitVec.sub_self]
    refine (ite_eq_left (by decide)).trans ?_
    change BitVec.setWidth 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine leads_have (fun m => Symbolic.Bytes m d [UInt8.ofNat n]) (byte _) fun one => ?_
  refine leads_branch (fun fits => ?_) fun full => ?_
  · have old : Fresh G m heap [(d, 5)] (d, n + 1) := fun x hit => by
      have hit' : Hits (d, 5) x := lt_of_lt_of_le (b := n + 1) hit fits
      have able := now.able (d, 5) (by simp) x hit'
      exact ⟨able.1, able.2.1, (now.held (d, 5) (by simp) x hit').live, fun _ => ⟨_, .head _, hit'⟩⟩
    refine leads_pushCopy (c := 5) (e := d) rt jumps code length few (by omega) (by go_state) frame
      (by region) (by region) link thread' args cells array
      (old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
        lt_of_lt_of_le (b := n + 1) hit fits) shown
      (Symbolic.Bytes.same value length (by region)) one (by simp only [readMemory])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [↓readPut, sum]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [readMemory]) (by simp only [readMemory])
  · rename' now => entry
    have now := entry
    go_run
    go_call msg.growSlice _ _ _ 1 1 n 5 1 with v heap ⟨cap', more, _, len', size', new, mine, copy⟩
    · exact types.byte.own
    · exact types.byte.read 0 8 1 (by decide)
    · rw [BitVec.ofNat_add]
    · exact (owned_front array (by decide)).toShown
    rw [Nat.add_comm] at len'
    go_run 1192
    refine leads_pushCopy (c := 1 * cap') (e := v 10) rt jumps code length few (by omega)
      (by go_state) frame (by region) (by region) link thread' args cells
      mine ?_ shown (Symbolic.Bytes.same value length (by region)) ?_ (by simp only [readMemory])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [readMemory]) (by simp only [readMemory])
    · intro x hit
      have h := entry.fresh (by region) new x (lt_of_lt_of_le (b := n + 1) hit (by omega))
      exact ⟨h.1, h.2.1, h.2.2.1, fun live => by
        obtain ⟨_, mem, _⟩ := h.2.2.2 live
        cases mem⟩
    · exact Symbolic.Bytes.copy (n := 1 * 1) (Symbolic.Bytes.same (n := 1) one rfl (by region))
        le_rfl copy

set_option maxRecDepth 65536 in
/-- addData gets the builder and a slice. -/
theorem leads_pushData (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdBlockContextRV64.image m)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10, 40), (d, 5)] [(r 11, n)] (G.deep + 112)
      (G.fee + 24))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (array : Owned G.p.readable G.p.writable 1 (d, 5)) (size : r 12 = BitVec.ofNat 64 n)
    (shown : Shown G.p.readable 1 (r 11, n)) (value : Symbolic.Bytes m (r 11) bytes)
    (at_ : BuilderAt m (r 10) d 0 5) :
    Leads G.p G.lib ⟨btcdRV64PushDataBase, r, m⟩ (Returned G ⟨btcdRV64PushDataBase, r, m⟩
      [(r 2 + 8#64, 24), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  go_start 112
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) some)]
  go_run
  have one : BitVec.ofNat 64 n + 18446744073709551615#64 = 0#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have finish (u : Nat → Word) (top : u 2 = r 2 + 18446744073709551504#64)
      (thread' : u 27 = G.thread) (at10 : u 10 = r 10) (at11 : u 11 = r 11)
      (at12 : u 12 = BitVec.ofNat 64 n) :=
    leads_pushTail rt msg types jumps code length some few (now.stores (by region)) frame
      away separate0 separate1 separate2 link thread args cells array shown
      (Symbolic.Bytes.same value length (by region))
      ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
        by simp only [readMemory]⟩ top thread' at10 at11 at12
      (by simp only [readMemory]) (by simp only [readMemory])
  refine leads_branch (fun alone => ?_) fun many => ?_
  · obtain rfl := one.mp alone
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
    obtain ⟨high, other⟩ := plain rfl x (.head _)
    have first := value 0 (Nat.zero_lt_one)
    rw [BitVec.add_zero] at first
    have low : readLE m (r 11) 1 = BitVec.ofNat 64 x.toNat := by
      rw [Btcd.RiscV.readByte, first]
      apply BitVec.eq_of_toNat_eq
      simp
    have lt := x.toNat_lt
    go_run
    rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    go_run
    have over : 16 < (BitVec.ofNat 64 x.toNat).toNat := by
      rw [BitVec.toNat_ofNat]
      omega
    rw [ite_eq_left over]
    go_run
    have differ : ¬129#64 = BitVec.ofNat 64 x.toNat := fun eq => other (by
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega)
    rw [ite_eq_right differ]
    exact finish _ (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [↓readPut])
  · exact finish _ (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])

end BtcLean.Impl.ISA.RV64.Chain
