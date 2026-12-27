import BtcLean.Impl.ISA.RV64.Chain.BtcdListStep
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
  # The loop of btcd's Block.Transactions on RV64

  The method makes a btcutil.Tx for each transaction of a block and stores its pointer in
  an array.

  Checked claims:
  * `leads_listLoop`: the loop makes the structures for the rest of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S₀ : Given} {b : BtcLean.Block} {u : Nat → Word}
  {a d sp entry base x : Word}

/-- The storage of the method and the facts about its caller. -/
structure ListRoom (G : Program) (u : Nat → Word) (base sp a : Word) : Prop where
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (sp, 88)
  /-- The place of the argument. -/
  spill : Owned G.p.readable G.p.writable 8 (sp + 96#64, 8)
  /-- The place of the slice and of the flag. -/
  cells : Owned G.p.readable G.p.writable 8 (a + 72#64, 32)
  /-- The frame does not meet the block. -/
  apart : Apart (sp, 88) (a + 72#64, 32)
  /-- The place of the argument does not meet it. -/
  apart' : Apart (sp + 96#64, 8) (a + 72#64, 32)
  /-- The stack pointer of the caller. -/
  top : u 2 = sp + 88#64
  /-- It is on the stack. -/
  high : (u 2).toNat ≤ G.top
  /-- The call starts at this stack pointer. -/
  base : base = u 2
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread

/-- A return from the method. -/
theorem ListRoom.leave {S : Given} {q : Nat → Word} {ws w l n : List (Word × Nat)}
    {cost depth k : Nat} {m₀ m m' : Memory} {out : (Nat → Word) → Memory → Prop}
    (room : ListRoom G u base sp a) (now : Now G S ⟨base, ws, cost, m₀⟩ sp depth w l n k m)
    (stores : Changes w m m') (at_ : x = u 1) (top : q 2 = sp + 88#64)
    (thread : q 27 = G.thread) (ok : out q m') :
    Leads G.p G.lib ⟨x &&& 18446744073709551614#64, q, m'⟩
      (Returned G ⟨entry, u, m₀⟩ ws cost out) := by
  obtain rfl := room.base
  exact now.back stores room.link at_ (top.trans room.top.symm) (thread.trans room.thread.symm)
    fun _ => ok

/-- What the method returns. -/
structure ListResult (G : Program) (S : Given) (m : Memory) (a d e : Word) (n : Nat)
    (rest : List Tx) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The slice. -/
  ptr : q 10 = d
  /-- Its length. -/
  len : q 11 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : q 12 = BitVec.ofNat 64 n
  /-- The block has the slice. -/
  ptr' : readLE heap (a + 72#64) 8 = d
  /-- It has the length. -/
  len' : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 n
  /-- It has the capacity. -/
  cap' : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 n
  /-- The flag is set. -/
  flag : readLE heap (a + 96#64) 1 = 1#64
  /-- The structures. -/
  boxes : ∃ bs, NewBoxes G S m heap e bs rest

/-- The rest of an array of pointers. -/
private theorem owned_rest {read write : Word → Prop} {k : Nat}
    (h : Owned read write 8 (e, 8 * (k + 1))) : Owned read write 8 (e + 8#64, 8 * k) := by
  have fit := h.read.1
  have even := h.aligned
  dsimp only at fit even
  have place (i : Nat) : e + 8#64 + BitVec.ofNat 64 i = e + BitVec.ofNat 64 (8 + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨⟨?_, ?_, fun i lt => ?_⟩, ?_, fun i lt => ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [place]
    exact h.read.2 _ (by dsimp only at lt ⊢; omega)
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [place]
    exact h.write.2 _ (by dsimp only at lt ⊢; omega)

/-- It does not meet the first pointer. -/
private theorem rest_apart {k : Nat} (small : k < 2 ^ 60) :
    Apart (e + 8#64, 8 * k) (e, 8) := fun x hit other => by
  have split : x - e = x - (e + 8#64) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Hits at hit other
  rw [split, BitVec.toNat_add] at other
  simp only [BitVec.toNat_ofNat] at hit other
  omega

set_option maxRecDepth 65536 in
/-- The loop makes the structures for the rest of the transactions. -/
theorem leads_listLoop (rt : Runtime G) (types : MerkleTypes S₀)
    (room : ListRoom G u base sp a)
    (few : b.txs.val.length ≤ 2 ^ 20)
    (shown : Shown G.p.readable 8 (a, 104)) (own₀ : Within S₀.I (a, 32))
    (msg : BlockAt G S₀ (S₀.data a) b)
    (raw : readLE S₀.start (a + 16#64) 8 = 0#64 ∨
      ∃ cap, RawAt G S₀ (a + 8#64) (Codec.encode b) cap) :
    ∀ (rest front : List Tx) (_ : b.txs.val = front ++ rest) (S : Given) (_ : Extends S₀ S)
      (r : Nat → Word) (m : Memory) (e : Word) (_ : Linked G.p BtcdJumpsRV64.image m)
      (_ : Linked G.p BtcdMerkleRV64.image m) (_ : Linked G.p BtcdSizesRV64.image m)
      (_ : Now G S ⟨base, [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * rest.length)],
        rest.length * G.fee, m⟩ sp (G.deep + 16)
        [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * rest.length)]
        [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * rest.length)] []
        (rest.length * G.fee) m)
      (_ : Owned G.p.readable G.p.writable 8 (e, 8 * rest.length))
      (_ : Away (e, 8 * rest.length) [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32)])
      (_ : Off G (e, 8 * rest.length)) (_ : r 2 = sp) (_ : r 27 = G.thread)
      (_ : r 10 = a) (_ : r 6 = e)
      (_ : r 7 = BitVec.ofNat 64 b.txs.val.length) (_ : r 8 = BitVec.ofNat 64 front.length)
      (_ : readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
        r 5 = BitVec.ofNat 64 (txPlace b.txs.val.length front))
      (_ : readLE m sp 8 = u 1) (_ : readLE m (sp + 96#64) 8 = a)
      (_ : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 b.txs.val.length)
      (_ : readLE m (a + 72#64) 8 = d)
      (_ : readLE m (a + 80#64) 8 = BitVec.ofNat 64 b.txs.val.length)
      (_ : readLE m (a + 88#64) 8 = BitVec.ofNat 64 b.txs.val.length)
      (_ : d + BitVec.ofNat 64 front.length <<< 3 = e)
      (_ : ∀ j < rest.length, readLE m (e + BitVec.ofNat 64 (8 * j)) 8 = 0#64),
      Leads G.p G.lib ⟨0x2b7738#64, r, m⟩
        (Returned G ⟨entry, u, m⟩
          [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * rest.length)]
          (rest.length * G.fee) (ListResult G S₀ m a d e b.txs.val.length rest)) := by
  have flag := rt.flag
  have frame := room.frame
  have spill := room.spill
  have cells := room.cells
  have apart := room.apart
  have apart' := room.apart'
  have total := msg.count.small
  intro rest
  induction rest with
  | nil =>
    intro front shape S more r m e jumps code sizes now array far off top thread at10 at6
      at7 at8 place back self num ptr len cap slot zeros
    have length : b.txs.val.length = front.length := by rw [shape, List.append_nil]
    have skirts := now.skirts
    have still := now.world.still
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr length.le)]
    go_run
    refine room.leave now (by region) rfl (by simp only [↓readPut])
      (by simp only [↓readPut]) ?_
    exact ⟨by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]; decide, [], .nil⟩
  | cons tx rest ih =>
    intro front shape S more r m e jumps code sizes now array far off top thread at10 at6
      at7 at8 place back self num ptr len cap slot zeros
    rw [List.length_cons] at now array far off zeros ⊢
    rw [Nat.add_mul, Nat.one_mul] at now ⊢
    refine leads_listStep (j := rest.length) rt types more jumps code sizes few shown own₀ msg raw
      shape rfl now frame spill cells array apart apart' far top thread at10 at6 at7 at8 place back
      self num ptr len cap zeros slot ?_
    intro q heap c box clear one here top thread at10 at6 at7 at8 at5 now back self num ptr len cap
      zeros jumps code sizes
    have still := now.world.still
    have length : b.txs.val.length = front.length + (rest.length + 1) := by
      rw [shape, List.length_append, List.length_cons]
    have away : ∀ s ∈ [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e + 8#64, 8 * rest.length)],
        Away s [(c, 64), (e, 8)] := by
      simp only [List.forall_mem_cons]
      exact ⟨by region, by region, by region,
        List.forall_mem_cons.mpr ⟨by region,
          List.forall_mem_singleton.mpr (rest_apart (by omega))⟩, List.forall_mem_nil _⟩
    have onward := now.keep (K := [(c, 64), (e, 8)])
      (w' := [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e + 8#64, 8 * rest.length)])
      (l' := [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e + 8#64, 8 * rest.length)])
      (List.forall_mem_cons.mpr ⟨(now.made _ List.mem_cons_self).lasting now.first
          (List.forall_mem_nil _), List.forall_mem_singleton.mpr
          ((off.part (by region)).lasting ((now.held (e, 8 * (rest.length + 1)) (by simp)).part
            (by region)))⟩) (by region) (by region) away
    have later := more.trans (extends_keep (rs := [(c, 64), (e, 8)]) still)
    have := ih (front ++ [tx]) (by rw [shape, List.append_assoc]; rfl) _ later q heap (e + 8#64)
      jumps code sizes onward (owned_rest array) (by region) (off.part (by region)) top thread
      at10 at6 at7 (by rw [at8, List.length_append, List.length_singleton]) at5 back self num ptr
      len cap (by
        rw [← slot, List.length_append, List.length_singleton, shift_three, shift_three,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add])
      (fun i lt => by
        have := zeros i lt
        rwa [Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this)
    refine this.mono fun t back => ?_
    have base := room.base
    subst base
    refine now.onward (by region) back fun out => ?_
    obtain ⟨ptr, len, cap, ptr', len', cap', flag, bs, boxes⟩ := out
    have same := back.still onward.world room.high onward.able
    refine ⟨ptr, len, cap, ptr', len', cap', flag, c :: bs, ?_⟩
    exact boxes.cons one (now.made _ List.mem_cons_self) box now.live back.live 
      ((read_still same (keep_within (List.mem_cons_of_mem _ List.mem_cons_self)) .refl).trans
        here)
      fun x hit => same x (keep_within List.mem_cons_self x hit)

end BtcLean.Impl.ISA.RV64.Chain
