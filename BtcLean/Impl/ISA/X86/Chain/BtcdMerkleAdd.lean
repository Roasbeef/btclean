import BtcLean.Impl.ISA.RV64.Chain.StoreAt
import BtcLean.Impl.ISA.X86.Chain.BtcdMerkleBranches
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.Width
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # Storing a root in the merkle store of btcd on x86-64

  The method `add` joins the new hash with the roots of the full trees of the
  same size. At the end it appends the result to the slice of the roots, which
  may move to a new array. This module is about the end of the method.

  Checked claims:
  * `leads_addAppend`: the method returns with one more root and one more leaf.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh)
open BtcLean.Impl.ISA.RV64.Chain (Roots StoreAt slot_part slot_owned slot_apart slot_word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The storage of the method `add`: its frame, the store, the array of the
roots and the place of its arguments. The method was entered with the registers `u` and
the memory `start`. -/
structure AddRoom (G : Program) (u : Nat → Word) (start : Memory) (s d : Word) (cap : Nat) :
    Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551464#64, 152)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551464#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The store. -/
  store : Owned (reads G.p) (writes G.p) 8 (s, 32)
  /-- The array. -/
  array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap)
  /-- The arguments. -/
  args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40)
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551464#64, 152)
    [(s, 32), (d, 32 * cap), (u 4 + 8#64, 40), (u 4, 8)]
  /-- The store does not. -/
  store_away : Away (s, 32) [(d, 32 * cap), (u 4 + 8#64, 40), (u 4, 8)]
  /-- The array does not. -/
  array_away : Away (d, 32 * cap) [(u 4 + 8#64, 40), (u 4, 8)]
  /-- The array is small. -/
  few : cap ≤ 1000

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {s d : Word}
  {cap n k cost : Nat} {roots : List Hash256} {y : Hash256} {writes_ new : List (Word × Nat)}
  {pc fs : Word} {f g : Flags} {out : (Nat → Word) → Memory → Prop}

/-- The ranges that the method uses. -/
abbrev storeRanges (a s d : Word) (cap : Nat) : List (Word × Nat) :=
  [(a + 18446744073709551464#64, 152), (s, 32), (d, 32 * cap), (a + 8#64, 40)]

/-- The state in the middle of the method. -/
structure AddState (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes_ new : List (Word × Nat)) (cost k : Nat) (s d : Word) (cap : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551464#64) (G.deep + 112)
    (storeRanges (u 4) s d cap) ((u 4, 8) :: storeRanges (u 4) s d cap) new k m
  /-- The function is loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 144 u start r m

/-- Name the facts about a part of the method. -/
macro (name := addResumeTactic) "add_resume " room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (obtain ⟨$(id `frame), $(id `below), $(id `top), $(id `link), $(id `thread),
       ⟨$(id `low_zero), $(id `high_zero)⟩, $(id `store), $(id `array), $(id `args), $(id `fa),
       $(id `sa), $(id `aa), $(id `slim)⟩ := $room
     obtain ⟨$(id `now), $(id `code), ⟨$(id `top_now), $(id `base_now), $(id `thread_now),
       $(id `low_now), $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩⟩ := $st
     unfold storeRanges at $(id `now):ident
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove that the state is one in the middle of the method. -/
macro (name := addStateTactic) "add_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway⟩)

set_option maxRecDepth 65536 in
/-- The end of the method stores the new root behind the others. -/
theorem leads_addPush (room : AddRoom G u start s d cap)
    (st : AddState G S u start writes_ new cost k s d cap r m)
    (self : r 0 = s) (len : r 2 = BitVec.ofNat 64 (roots.length + 1)) (at_ : r 8 = d)
    (from_ : r 3 = u 4 + 18446744073709551575#64)
    (value : Symbolic.Bytes m (u 4 + 18446744073709551575#64) y.bytes)
    (data : readLE m s 8 = d) (size : readLE m (s + 16#64) 8 = BitVec.ofNat 64 cap)
    (leaves : readLE m (s + 24#64) 8 = BitVec.ofNat 64 n) (old : Roots m d roots)
    (fit : roots.length < cap)
    (result : ∀ q heap, (∀ r ∈ new, Fresh G.base start heap [] r) →
      StoreAt heap s d cap (n + 1) (y :: roots) → out q heap) :
    Leads G.p G.lib ⟨0x7b6b64#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  add_resume room st
  have part := slot_part (d := d) fit (by omega)
  have place := slot_owned array fit
  have free : Away (d + BitVec.ofNat 64 (32 * roots.length), 32)
      [(u 4 + 18446744073709551464#64, 152), (s, 32), (u 4 + 8#64, 40), (u 4, 8)] :=
    away_cons (apart_parts' (fa _ (.tail _ (.head _))) part .refl)
      (away_cons (apart_parts' (sa _ (.head _)) part .refl)
        (away_cons (apart_parts (aa _ (.head _)) part .refl)
          (away_cons (apart_parts (aa _ (.tail _ (.head _))) part .refl) away_nil)))
  have below' := slot_apart (d := d) (i := roots.length) (by omega)
  have word := slot_word d roots.length
  have low : Part (d, 32 * roots.length) (d, 32 * cap) := .head (by omega)
  have rest : Away (d, 32 * roots.length)
      [(u 4 + 18446744073709551464#64, 152), (s, 32), (u 4 + 8#64, 40), (u 4, 8)] :=
    away_cons (apart_parts' (fa _ (.tail _ (.head _))) low .refl)
      (away_cons (apart_parts' (sa _ (.head _)) low .refl)
        (away_cons (apart_parts (aa _ (.head _)) low .refl)
          (away_cons (apart_parts (aa _ (.tail _ (.head _))) low .refl) away_nil)))
  xgo_run 371
  rw [word]
  generalize place_eq : d + BitVec.ofNat 64 (32 * roots.length) = e at part place free below' ⊢
  replace now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551464#64)
      (G.deep + 112) ((e, 32) :: storeRanges (u 4) s d cap)
      ((e, 32) :: (u 4, 8) :: storeRanges (u 4) s d cap) new k m :=
    now.less (List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.tail _ (.head _)), part⟩,
      fun _ mem => ⟨_, mem, .refl⟩⟩) (List.forall_mem_cons.mpr
        ⟨⟨_, .tail _ (.tail _ (.tail _ (.head _))), part⟩, fun _ mem => ⟨_, mem, .refl⟩⟩)
      (fun _ mem => ⟨_, mem, .refl⟩) le_rfl le_rfl
  unfold storeRanges at now
  replace skirts := now.skirts
  xgo_run
  xgo_return
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [readMemory]
  · simp only [readMemory, List.length_cons]
  · simp only [readMemory]
  · simp only [readMemory, BitVec.ofNat_add]
  · rw [place_eq]
    xgo_hash value with y.length_val
  · exact old.same le_rfl (by omega) (by region)

/-- The array of the store behind the method. It has moved if there was no room
for `len` roots. -/
def Moved (G : Program) (start heap : Memory) (d : Word) (cap len : Nat) (d' : Word) (cap' : Nat) :
    Prop :=
  (d' = d ∧ cap' = cap ∧ len ≤ cap) ∨ (cap < len ∧ len ≤ cap' ∧ cap' ≤ 1000 ∧
    Fresh G.base start heap [] (d', 32 * cap') ∧
      Owned (reads G.p) (writes G.p) 8 (d', 32 * cap'))

/-- The cost of the move to a new array. -/
def moveCost (G : Program) (cap len : Nat) : Nat :=
  if cap < len then G.fee + 4 * (32 * len) else 0

set_option maxRecDepth 65536 in
/-- The method appends the new root to the slice. -/
theorem leads_addAppend (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (room : AddRoom G u start s d cap)
    (st : AddState G S u start writes_ [] cost k s d cap r m)
    (own : readLE m (u 4 + 40#64) 8 = s) (self : r 0 = s)
    (from_ : r 3 = u 4 + 18446744073709551575#64)
    (value : Symbolic.Bytes m (u 4 + 18446744073709551575#64) y.bytes)
    (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap) (short : roots.length < 64)
    (enough : moveCost G cap (roots.length + 1) ≤ k)
    (result : ∀ q heap d' cap', Moved G start heap d cap (roots.length + 1) d' cap' →
      StoreAt heap s d' cap' (n + 1) (y :: roots) → out q heap) :
    Leads G.p G.lib ⟨0x7b6b05#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  have whole := room
  add_resume room st
  obtain ⟨data, len, size, leaves, roots'⟩ := at_
  have flag := rt.flag
  xgo_run
  rw [← BitVec.ofNat_add]
  have fits : (BitVec.ofNat 64 (roots.length + 1)).toNat ≤ (BitVec.ofNat 64 cap).toNat ↔
      roots.length + 1 ≤ cap := by
    simp only [BitVec.toNat_ofNat]
    omega
  by_cases more : roots.length + 1 ≤ cap
  · rw [ite_eq_left (fits.mpr more)]
    exact leads_addPush whole (by add_state) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      (by xtx_fact) value data size leaves roots' more fun q heap _ store =>
        result q heap d cap (.inl ⟨rfl, rfl, more⟩) store
  rw [ite_eq_right (fits.not.mpr more)]
  rw [moveCost, ite_eq_left (by omega)] at enough
  obtain rfl : cap = roots.length := by omega
  have type : Within S.I (0xa0a820#64, 48) := types.hash.own
  have width : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  xgo_run
  refine leads_have (fun heap => Roots heap d roots) (roots'.same le_rfl (by omega) (by region))
    fun roots' => ?_
  xgo_call msg.growSlice _ _ _ _ _ 32 roots.length 1 roots.length 8 with q heap
    ⟨cap', more', few', len', size', new, mine, copy⟩
  replace roots' := roots'.copy le_rfl copy
  clear copy
  xgo_run
  xgo_meet 0x7b6b53 [0, 2, 3] with v heap
  xgo_run 356
  refine leads_addPush (S := S) (new := [(q 0, 32 * cap')]) (k := 0) (y := y)
    ⟨frame, below, by xtx_fact, link, thread, ⟨low_zero, high_zero⟩, store, mine, args,
      by region, by region, by region, by omega⟩ ?_ (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (value.same y.length_val (by region)) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (roots'.same (n := 32 * cap') (by omega) (by omega) (by region)) more' fun v heap made store =>
      result v heap _ _ (.inr ⟨by omega, more', by omega, made _ (.head _), mine⟩) store
  add_state

end BtcLean.Impl.ISA.X86.Chain
