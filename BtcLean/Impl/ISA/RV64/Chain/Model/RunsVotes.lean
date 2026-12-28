import BtcLean.Impl.ISA.RV64.Chain.BtcdDeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.RV64.Chain.Model.Nodes
import BtcLean.Impl.ISA.RV64.Chain.Model.Prepared
import BtcLean.Impl.ISA.RV64.Chain.Model.Votes

/-!
  # btcd's deploymentState runs in the simple program

  The chain has one block. The free page behind it gets a BlockChain, the block index with
  this block, the parameters of six soft forks with their timers, and an empty map of states for
  each soft fork.

  Checked claims:
  * `runs_deploymentStates`: deploymentState returns for each block and each soft fork in a
    program that meets all its assumptions at once. So its theorem says something.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BlockRules
open Go Wide

/-- The address of the objects of the soft forks. They lie behind the chain. -/
abbrev voteBase : Word := 0x0f001100#64

/-- A word of a soft fork's parameters. -/
def forkWord (F : SoftFork) (start stop : Nat) : Nat → Nat
  | 0 => F.bit + F.lowest * 2 ^ 32
  | 1 => F.votes + F.always * 2 ^ 32
  | 2 => btcdRV64StarterTableBase.toNat
  | 3 => start
  | 4 => btcdRV64EnderTableBase.toNat
  | _ => stop

/-- A word of a timer. -/
def timerWord (t : Option Nat) : Nat → Nat
  | 0 => btcdRV64ClockTableBase.toNat
  | 1 => 0x0f001180
  | 3 => t.elim 0 (· + epoch)
  | _ => 0

/-- The words behind the chain. The index is at `voteBase`, its map at 64, the BlockChain at
128, the six cells with the maps of states at 464, these maps at 512, the parameters at 608 and
the twelve timers at 1104. -/
def voteWord (F : Nat → SoftFork) (period threshold k : Nat) : Nat :=
  match k with
  | 6 => 0x0f001140
  | 8 => 0x0f001150
  | 15 => 0x0f001000
  | 22 => 0x0f001360
  | 36 => 0x0f001100
  | 55 => 0x0f0012d0
  | 56 => 6
  | 101 => threshold + period * 2 ^ 32
  | _ =>
    if 58 ≤ k ∧ k < 64 then 0x0f001300 + 16 * (k - 58)
    else if 102 ≤ k ∧ k < 138 then
      forkWord (F ((k - 102) / 6)) (0x0f001550 + 80 * ((k - 102) / 6))
        (0x0f001578 + 80 * ((k - 102) / 6)) ((k - 102) % 6)
    else if 138 ≤ k ∧ k < 198 then
      timerWord (if (k - 138) / 5 % 2 = 0 then (F ((k - 138) / 10)).start
        else (F ((k - 138) / 10)).stop) ((k - 138) % 5)
    else 0

/-- A byte behind the chain. The bytes from 80 to 111 are the key of the index entry. -/
def voteByte (w : Nat → Nat) (key : List (BitVec 8)) (off : Nat) : BitVec 8 :=
  if 80 ≤ off ∧ off < 112 then key.getD (off - 80) 0
  else BitVec.ofNat 8 (w (off / 8) >>> (8 * (off % 8)))

/-- The memory with these objects behind the chain. -/
def voteMemory (w : Nat → Nat) (key : List (BitVec 8)) (m : Memory) : Memory := fun x =>
  if (x - voteBase).toNat < 1584 then voteByte w key (x - voteBase).toNat else m x

/-- The tree of an index that knows only the block `h`. -/
def oneTree (h : BlockHeader) (H : Hash256) : List BlockHeader := if H = h.hash then [h] else []

variable {w : Nat → Nat} {key : List (BitVec 8)} {m : Memory} {F : Nat → SoftFork}
  {period threshold : Nat}

private theorem vote_offset {off : Nat} (lt : off < 1584) :
    (voteBase + BitVec.ofNat 64 off - voteBase).toNat = off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

private theorem byte_of {W v r j n : Nat} (value : (W >>> (8 * r)) % 2 ^ (8 * n) = v) (lt : j < n) :
    BitVec.ofNat 8 (W >>> (8 * (r + j))) = BitVec.ofNat 8 (v >>> (8 * j)) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have low : 8 * j + i < 8 * n := by omega
  simp only [BitVec.getLsbD_ofNat, ← value, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    decide_eq_true low, Bool.true_and]
  rw [Nat.mul_add, Nat.add_assoc]

/-- A part of a word behind the chain. -/
theorem read_vote (off n v : Nat) (fit : off % 8 + n ≤ 8) (inside : off + n ≤ 1584)
    (clear : off + n ≤ 80 ∨ 112 ≤ off)
    (value : (w (off / 8) >>> (8 * (off % 8))) % 2 ^ (8 * n) = v) :
    readLE (voteMemory w key m) (voteBase + BitVec.ofNat 64 off) n = BitVec.ofNat 64 v := by
  have small : v < 2 ^ (8 * n) := value ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have holds : Holds ⟨fun _ => True, voteMemory w key m⟩ (0x0f001100 + off) (le n v) := by
    refine ⟨by rw [le_length]; omega, fun j lt => ⟨trivial, ?_⟩⟩
    rw [le_length] at lt
    have here : BitVec.ofNat 64 (0x0f001100 + off + j) = voteBase + BitVec.ofNat 64 (off + j) := by
      rw [Nat.add_assoc, BitVec.ofNat_add]
    change voteMemory w key m _ = _
    rw [here, voteMemory, vote_offset (by omega), ite_eq_left (by omega), voteByte,
      ite_eq_right (by omega), show (off + j) / 8 = off / 8 by omega,
      show (off + j) % 8 = off % 8 + j by omega, byte_of value lt]
    simp [le]
  have := holds.number (by omega) small
  rwa [BitVec.ofNat_add] at this

/-- The key of the index entry. -/
theorem key_vote (few : key.length = 32) :
    keyAt (voteMemory w key m) (voteBase + 80#64) 32 = key := by
  refine List.ext_getElem (by rw [few]; simp [keyAt]) fun i one two => ?_
  have lt : i < 32 := few ▸ two
  have here : voteBase + 80#64 + BitVec.ofNat 64 i = voteBase + BitVec.ofNat 64 (80 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [keyAt, List.getElem_map, List.getElem_range]
  rw [here, voteMemory, vote_offset (by omega), ite_eq_left (by omega), voteByte,
    ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem]

/-- The words of the parameters of a soft fork. -/
theorem fork_word {id j : Nat} (lt : id < 6) (lt' : j < 6) :
    voteWord F period threshold (102 + 6 * id + j) =
      forkWord (F id) (0x0f001550 + 80 * id) (0x0f001578 + 80 * id) j := by
  unfold voteWord
  split <;> try omega
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show (102 + 6 * id + j - 102) / 6 = id by omega,
    show (102 + 6 * id + j - 102) % 6 = j by omega]

/-- The words of a timer. -/
theorem timer_word {t j : Nat} (lt : t < 12) (lt' : j < 5) :
    voteWord F period threshold (138 + 5 * t + j) =
      timerWord (if t % 2 = 0 then (F (t / 2)).start else (F (t / 2)).stop) j := by
  unfold voteWord
  split <;> try omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (138 + 5 * t + j - 138) / 5 = t by omega,
    show (138 + 5 * t + j - 138) / 10 = t / 2 by omega,
    show (138 + 5 * t + j - 138) % 5 = j by omega]

/-- deploymentState returns in this program. The chain and the index have the block `h`, and
the soft forks are any with small numbers. -/
theorem runs_deploymentStates (h : BlockHeader) (F : Nat → SoftFork)
    (forks : ∀ id < 6, (F id).bit < 32 ∧ (F id).lowest < 2 ^ 32 ∧ (F id).votes < 2 ^ 32 ∧
      (F id).always < 2 ^ 32)
    (times : ∀ id < 6, (∀ n ∈ (F id).start, n < 2 ^ 61) ∧ ∀ n ∈ (F id).stop, n < 2 ^ 61)
    (period threshold : Nat) (two : 2 ≤ period) (short : period < 2 ^ 31)
    (few : threshold < 2 ^ 32) (fork : Nat) (known : fork < 5) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (ds : List (Word × Nat)),
      ChainAt G S (r 11) [h] ∧ r 12 = BitVec.ofNat 64 fork ∧
      Leads G.p G.lib ⟨deploymentBase, r, m⟩
        (Returned G ⟨deploymentBase, r, m⟩ ((r 2 + 8#64, 24) :: ds)
          (G.fee + periodCost G states 0 1) fun q heap => q 11 = 0#64 ∧
            (q 10 &&& 255#64 = 3#64 ↔ (F fork).state period threshold [h] = .active)) := by
  have size : (chainBytes 0x0f001000 [h]).length = 256 :=
    chainBytes_length (show 1 ≤ 4096 by decide)
  have fits : (chainBytes 0x0f001000 [h]).toArray.size ≤ 0x100000 := by
    rw [List.size_toArray]
    omega
  obtain ⟨S, S_⟩ : ∃ S : Given, S = given (parts (chainBytes 0x0f001000 [h]).toArray) := ⟨_, rfl⟩
  have voting : VoteInput simple S := S_ ▸ voteInput_loaded fits
  have periods : PeriodLibs simple S indexMaps states 0x5de560#64 logObject 0x2bb4a0#64
      traceFunction := S_ ▸ simple_periodLibs fits
  obtain ⟨r, args, call⟩ := given_called (serve := fun pc => (table.lookup pc).getD id) rfl rfl
    (chainBytes 0x0f001000 [h]) (by omega)
    (fun k => if k = 10 then 0x0f001180#64 else if k = 11 then 0x0f001000#64 else
      BitVec.ofNat 64 fork) (spill := 24) (depth := 1264) (calls := 6) (by decide) (by decide)
    (by decide)
  change Called (given _) r (first _) _ 24 1264 6 simple at call
  rw [← S_] at call
  obtain ⟨m, m_⟩ : ∃ m : Memory, m = first (parts (chainBytes 0x0f001000 [h]).toArray) := ⟨_, rfl⟩
  rw [← m_] at call
  have r10 := args 10 (by decide) (by decide) (by decide)
  have r11 := args 11 (by decide) (by decide) (by decide)
  have r12 := args 12 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at r10 r11 r12
  have chain : ChainAt simple S 0x0f001000#64 [h] :=
    call.holds.chain (serve := fun pc => (table.lookup pc).getD id) (by decide) (by decide)
      (show 1 ≤ 4096 by decide)
  have node : Within S.I (0x0f001000#64, 256) := call.holds.within size.ge
  obtain ⟨m', at_⟩ : ∃ m' : Memory,
      m' = voteMemory (voteWord F period threshold) (hashKey h.hash) m := ⟨_, rfl⟩
  have ready := call.behind 1584 (by decide)
  have behind : BitVec.ofNat 64 (0x0f001000 + (chainBytes 0x0f001000 [h]).length) = voteBase := by
    rw [size]
  rw [behind] at ready
  have writes : Changes [(r 2 + 8#64, 24), (voteBase, 1584)] m m' := fun x off => by
    rw [at_]
    exact ite_eq_right (outside_iff.mp off _ (.tail _ (.head _)))
  obtain ⟨ds, ds_⟩ : ∃ ds : List (Word × Nat),
      ds = (0x0f001128#64, 4) :: (List.range 6).map
        fun k => (BitVec.ofNat 64 (0x0f001300 + 16 * k), 8) := ⟨_, rfl⟩
  have cell : ∀ s ∈ ds, Part s (0x0f001128#64, 4) ∨ Part s (0x0f001300#64, 96) := by
    rw [ds_]
    refine List.forall_mem_cons.mpr ⟨.inl fun _ => id, fun s mem => .inr ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hk
    interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd] <;> region
  have far : Away (r 2 + 8#64, 24) [(voteBase, 1584)] := ready.separate.1
  have use : Covered ds ([(r 2 + 8#64, 24), (voteBase, 1584)] ++ []) := fun s mem => by
    refine ⟨(voteBase, 1584), .tail _ (.head _), ?_⟩
    rcases cell s mem with part | part
    · exact fun x hit => (show Part (0x0f001128#64, 4) (voteBase, 1584) by region) x (part x hit)
    · exact fun x hit => (show Part (0x0f001300#64, 96) (voteBase, 1584) by region) x (part x hit)
  have kept : ∀ s ∈ ds, Away s [(voteBase, 40), (voteBase + 48#64, 464),
      (voteBase + 608#64, 976)] := by
    rw [ds_]
    refine List.forall_mem_cons.mpr ⟨by region, fun s mem => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hk
    interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd] <;> region
  have apart : Separate [(r 2 + 8#64, 24)] ds := by
    refine separate_of (List.pairwise_singleton _ _) (List.forall_mem_singleton.mpr
      fun t mem x one other => ?_)
    obtain ⟨q, own, part⟩ := use t mem
    rcases List.mem_append.mp own with own | own
    · rcases List.mem_cons.mp own with rfl | own
      · rcases cell t mem with inner | inner
        · exact far (voteBase, 1584) (.head _) x one
            ((show Part (0x0f001128#64, 4) (voteBase, 1584) by region) x (inner x other))
        · exact far (voteBase, 1584) (.head _) x one
            ((show Part (0x0f001300#64, 96) (voteBase, 1584) by region) x (inner x other))
      · obtain rfl := List.mem_singleton.mp own
        exact far _ (.head _) x one (part x other)
    · cases own
  have low : ∀ s ∈ [(voteBase, 40), (voteBase + 48#64, 464), (voteBase + 608#64, 976)],
      Off simple s := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_singleton.mpr ?_⟩⟩
    all_goals
      intro x hit
      left
      change x.toNat < 0x20000000
    · have hit : (x - voteBase).toNat < 40 := hit
      bv_omega
    · have hit : (x - (voteBase + 48#64)).toNat < 464 := hit
      bv_omega
    · have hit : (x - (voteBase + 608#64)).toNat < 976 := hit
      bv_omega
  obtain ⟨start, e⟩ := ready.prepared (rs' := [(r 2 + 8#64, 24)]) (l' := ds)
    (K := [(voteBase, 40), (voteBase + 48#64, 464), (voteBase + 608#64, 976)]) writes
    (by region) use apart (by region) low
    (List.forall_mem_singleton.mpr fun s mem x one other => by
      refine far (voteBase, 1584) (.head _) x one ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (show Part (voteBase, 40) (voteBase, 1584) by region) x other
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (show Part (voteBase + 48#64, 464) (voteBase, 1584) by region) x other
      obtain rfl := List.mem_singleton.mp mem
      exact (show Part (voteBase + 608#64, 976) (voteBase, 1584) by region) x other)
  have able : ∀ s ∈ ds, Able simple
      (S.keep m' [(voteBase, 40), (voteBase + 48#64, 464), (voteBase + 608#64, 976)]) s := by
    intro s mem
    have one := ready.able (voteBase, 1584) (.tail _ (.head _))
    obtain ⟨q, own, part⟩ := use s mem
    refine Able.keep (fun x hit => ?_) (kept s mem)
    rcases cell s mem with inner | inner
    · exact one x ((show Part (0x0f001128#64, 4) (voteBase, 1584) by region) x (inner x hit))
    · exact one x ((show Part (0x0f001300#64, 96) (voteBase, 1584) by region) x (inner x hit))
  have still : Still S.I S.start m' := fun x own => (e.same x own).symm ▸ rfl
  have first : Within (S.keep m' [(voteBase, 40), (voteBase + 48#64, 464),
      (voteBase + 608#64, 976)]).I (voteBase, 40) := keep_within (.head _)
  have mid : Within (S.keep m' [(voteBase, 40), (voteBase + 48#64, 464),
      (voteBase + 608#64, 976)]).I (voteBase + 48#64, 464) := keep_within (.tail _ (.head _))
  have last : Within (S.keep m' [(voteBase, 40), (voteBase + 48#64, 464),
      (voteBase + 608#64, 976)]).I (voteBase + 608#64, 976) :=
    keep_within (.tail _ (.tail _ (.head _)))
  have start_ : (S.keep m' [(voteBase, 40), (voteBase + 48#64, 464),
      (voteBase + 608#64, 976)]).start = m' := rfl
  generalize S.keep m' [(voteBase, 40), (voteBase + 48#64, 464),
    (voteBase + 608#64, 976)] = S' at *
  have word (off n v : Nat) (fit : off % 8 + n ≤ 8) (inside : off + n ≤ 1584)
      (clear : off + n ≤ 80 ∨ 112 ≤ off)
      (value : (voteWord F period threshold (off / 8) >>> (8 * (off % 8))) % 2 ^ (8 * n) = v) :
      readLE m' (voteBase + BitVec.ofNat 64 off) n = BitVec.ofNat 64 v := by
    rw [at_]
    exact read_vote off n v fit inside clear value
  have places : ∀ (a : Word) (n : Nat), a.toNat % 8 = 0 → a.toNat + n ≤ 2 ^ 64 →
      Shown simple.p.readable 8 (a, n) := fun a n even fits => ⟨even, fits, fun _ _ => trivial⟩
  have size' : readLE m' 0x0f001140#64 8 = 0x0f001150#64 := word 64 8 _ (by decide) (by decide)
    (by decide) rfl
  have value : readLE m' 0x0f001178#64 8 = 0x0f001000#64 := word 120 8 _ (by decide)
    (by decide) (by decide) rfl
  have entry_key : keyAt m' 0x0f001150#64 32 = hashKey h.hash := by
    rw [at_]
    exact key_vote (by simp [hashKey, h.hash.length_val])
  have f_of (H : Hash256) : valueIn m' [0x0f001150#64] (hashKey H) =
      if H = h.hash then 0x0f001000#64 else 0#64 := by
    have value' : readLE m' (0x0f001150#64 + 40#64) 8 = 0x0f001000#64 := value
    simp only [valueIn, entry_key, value']
    exact if_congr ⟨fun eq => (hashKey_injective eq).symm, fun eq => eq ▸ rfl⟩ rfl rfl
  have tree : TreeAt simple S' (valueIn m' [0x0f001150#64]) (oneTree h) := by
    constructor
    · intro H
      rw [f_of, oneTree]
      split
      · exact e.chain chain
      · rfl
    · intro H some
      rw [f_of]
      by_cases same : H = h.hash
      · rw [ite_eq_left same]
        exact e.within (node.part (by region))
      · exact absurd (ite_eq_right same) some
    · intro H x y l eq
      rw [oneTree] at eq
      split at eq <;> simp at eq
  have mapped : IndexAt simple indexMaps S' voteBase (valueIn m' [0x0f001150#64]) 1 := by
    have pointer : readLE S'.start (voteBase + 48#64) 8 = 0x0f001140#64 := by
      rw [start_]
      exact word 48 8 _ (by decide) (by decide) (by decide) rfl
    refine ⟨places _ _ (by decide) (by decide), mid.part (by region),
      [(0x0f001140#64, 16), (0x0f001150#64, 48)], ?_, ?_⟩
    · rw [pointer, start_]
      refine ⟨places _ _ (by decide) (by decide), ⟨_, .head _, fun _ => id⟩, ?_,
        [0x0f001150#64], ⟨size', by decide, ?_, ?_⟩, le_rfl, rfl⟩
      · exact word 72 8 0 (by decide) (by decide) (by decide) rfl
      · exact ⟨places _ _ (by decide) (by decide), ⟨_, .tail _ (.head _), first_part
          (by decide)⟩, ⟨_, .tail _ (.head _), part_at (i := 40) (by decide) (by decide)⟩,
          by region⟩
      · exact word 112 8 0 (by decide) (by decide) (by decide) rfl
    · refine List.forall_mem_cons.mpr ⟨mid.part (by region),
        List.forall_mem_singleton.mpr (mid.part (by region))⟩
  let N : VotePlace := ⟨oneTree h, F, period, threshold,
    fun k => BitVec.ofNat 64 (0x0f001300 + 16 * k), voteBase, 1⟩
  have free : readLE m' (voteBase + 40#64) 4 = 0#64 :=
    word 40 4 0 (by decide) (by decide) (by decide) rfl
  have site : VoteSite simple S' indexMaps N.T 0x0f001180#64 N.i
      (valueIn m' [0x0f001150#64]) 1 := by
    refine ⟨places _ _ (by decide) (by decide), mid.part (by region), ?_, ?_, ?_, mapped, tree⟩
    · rw [start_]
      exact word 288 8 _ (by decide) (by decide) (by decide) rfl
    · have at40 : Able simple S' (0x0f001128#64, 4) := able _ (ds_ ▸ .head _)
      change Owned simple.p.readable simple.p.writable 4 (0x0f001128#64, 4)
      refine ⟨⟨by decide, by decide, fun _ _ => trivial⟩, by decide, fun i lt => ?_⟩
      exact (at40 _ (hits_offset lt)).1
    · intro x hit
      left
      change x.toNat < 0x20000000
      have hit : (x - 0x0f001128#64).toNat < 4 := hit
      bv_omega
  have window : WindowAt simple S' 0x0f001180#64 N.period N.threshold := by
    have pointer : readLE S'.start (0x0f001180#64 + 48#64) 8 = 0x0f001360#64 := by
      rw [start_]
      exact word 176 8 _ (by decide) (by decide) (by decide) rfl
    have both : voteWord F period threshold 101 = threshold + period * 2 ^ 32 := rfl
    refine ⟨places _ _ (by decide) (by decide), mid.part (by region), ?_, ?_, ?_, ?_,
      Nat.lt_of_lt_of_le Nat.zero_lt_two two, short, few⟩
    · rw [pointer]
      exact places _ _ (by decide) (by decide)
    · rw [pointer]
      exact last.part (by region)
    · rw [pointer, start_]
      refine word 808 4 _ (by decide) (by decide) (by decide) ?_
      change (voteWord F period threshold 101 >>> 0) % 2 ^ 32 = threshold
      rw [both, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt few]
    · rw [pointer, start_]
      refine word 812 4 _ (by decide) (by decide) (by decide) ?_
      change (voteWord F period threshold 101 >>> 32) % 2 ^ 32 = period
      rw [both, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
        Nat.div_eq_of_lt few, Nat.zero_add, Nat.mod_eq_of_lt (short.trans (by decide))]
  have timer (t : Nat) (lt : t < 12) (time : Option Nat)
      (same : time = if t % 2 = 0 then (F (t / 2)).start else (F (t / 2)).stop)
      (bound : ∀ n ∈ time, n < 2 ^ 61) :
      TimerAt simple S' (voteBase + BitVec.ofNat 64 (1104 + 40 * t)) 0x0f001180#64 time := by
    have field (j : Nat) (lt' : j < 5) (v : Nat) (value : timerWord time j = v)
        (wide : v < 2 ^ 64) :
        readLE S'.start (voteBase + BitVec.ofNat 64 (1104 + 40 * t) + BitVec.ofNat 64 (8 * j)) 8 =
          BitVec.ofNat 64 v := by
      rw [start_, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine word _ 8 v (by omega) (by omega) (by omega) ?_
      rw [show (1104 + 40 * t + 8 * j) / 8 = 138 + 5 * t + j by omega,
        show (1104 + 40 * t + 8 * j) % 8 = 0 by omega, timer_word lt lt', ← same,
        Nat.mul_zero, Nat.shiftRight_zero, value, Nat.mod_eq_of_lt wide]
    have zero := field 0 (by decide) btcdRV64ClockTableBase.toNat rfl (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at zero
    have nat : (voteBase + BitVec.ofNat 64 (1104 + 40 * t)).toNat = 0x0f001550 + 40 * t := by
      have : (BitVec.ofNat 64 (1104 + 40 * t)).toNat = 1104 + 40 * t := by
        rw [BitVec.toNat_ofNat]
        omega
      rw [BitVec.toNat_add, this, show voteBase.toNat = 0x0f001100 from rfl]
      omega
    refine ⟨places _ _ (by rw [nat]; omega) (by rw [nat]; omega), (last.part ?_), zero,
      field 1 (by decide) 0x0f001180 rfl (by decide), field 2 (by decide) 0 rfl (by decide), ?_,
      bound⟩
    · have here : voteBase + BitVec.ofNat 64 (1104 + 40 * t) =
          voteBase + 608#64 + BitVec.ofNat 64 (496 + 40 * t) := by
        rw [BitVec.add_assoc voteBase 608#64, show (608#64 : Word) +
          BitVec.ofNat 64 (496 + 40 * t) = BitVec.ofNat 64 (1104 + 40 * t) by
            rw [show (608#64 : Word) = BitVec.ofNat 64 608 from rfl, ← BitVec.ofNat_add]
            congr 1
            omega]
      rw [here]
      exact part_offset (i := 496 + 40 * t) (j := 40) (n := 976) (by omega) (by decide)
    · have small : time.elim 0 (· + epoch) < 2 ^ 64 := by
        cases time with
        | none => decide
        | some n =>
          have := bound n rfl
          change n + 62135596800 < 2 ^ 64
          omega
      refine (field 3 (by decide) _ rfl small).trans ?_
      cases time <;> rfl
  have forksAt : DeploymentsAt simple S' 0x0f001180#64 0x0f0012d0#64 N.F N.p := by
    have pointer : readLE S'.start (0x0f001180#64 + 48#64) 8 = 0x0f001360#64 := by
      rw [start_]
      exact word 176 8 _ (by decide) (by decide) (by decide) rfl
    refine ⟨?_, ?_, places _ _ (by decide) (by decide), mid.part (by region), ?_, ?_,
      places _ _ (by decide) (by decide), mid.part (by region), ?_⟩
    · rw [pointer]
      exact ⟨by decide, by decide, fun _ _ => trivial⟩
    · intro k lt
      rw [pointer]
      obtain ⟨bit, lowest, votes, always⟩ := forks k lt
      have here : 0x0f001360#64 + 208#64 + BitVec.ofNat 64 (48 * k) =
          voteBase + BitVec.ofNat 64 (816 + 48 * k) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      have field (j n v : Nat) (lt' : j < 6) (shift : Nat) (fit : shift + n ≤ 8)
          (value : (forkWord (F k) (0x0f001550 + 80 * k) (0x0f001578 + 80 * k) j >>>
            (8 * shift)) % 2 ^ (8 * n) = v) :
          readLE S'.start (voteBase + BitVec.ofNat 64 (816 + 48 * k) +
            BitVec.ofNat 64 (8 * j + shift)) n = BitVec.ofNat 64 v := by
        rcases Nat.eq_zero_or_pos n with rfl | pos
        · simp only [Nat.mul_zero, pow_zero, Nat.mod_one] at value
          subst value
          rfl
        rw [start_, BitVec.add_assoc, ← BitVec.ofNat_add]
        refine word _ n v (by omega) (by omega) (by omega) ?_
        rw [show (816 + 48 * k + (8 * j + shift)) / 8 = 102 + 6 * k + j by omega,
          show (816 + 48 * k + (8 * j + shift)) % 8 = shift by omega, fork_word lt lt']
        exact value
      have nat : (voteBase + BitVec.ofNat 64 (816 + 48 * k)).toNat = 0x0f001430 + 48 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have inside : Within S'.I (voteBase + BitVec.ofNat 64 (816 + 48 * k), 48) := by
        have eq : voteBase + BitVec.ofNat 64 (816 + 48 * k) =
            voteBase + 608#64 + BitVec.ofNat 64 (208 + 48 * k) := by
          rw [BitVec.add_assoc voteBase 608#64, show (608#64 : Word) +
            BitVec.ofNat 64 (208 + 48 * k) = BitVec.ofNat 64 (816 + 48 * k) by
              rw [show (608#64 : Word) = BitVec.ofNat 64 608 from rfl, ← BitVec.ofNat_add]
              congr 1
              omega]
        rw [eq]
        exact last.part (part_offset (i := 208 + 48 * k) (j := 48) (n := 976) (by omega)
          (by decide))
      rw [here]
      refine ⟨fun zero => ?_, places _ _ (by omega) (by omega), inside, ?_, bit, ?_, ?_, ?_,
        ⟨lowest, votes, always⟩, ?_, ?_, ?_, ?_⟩
      · have := congrArg BitVec.toNat zero
        rw [nat, BitVec.toNat_ofNat] at this
        omega
      · have := field 0 1 (F k).bit (by decide) 0 (by decide) (by
          change ((F k).bit + (F k).lowest * 2 ^ 32) >>> 0 % 2 ^ 8 = _
          rw [Nat.shiftRight_zero]
          omega)
        rwa [BitVec.add_zero] at this
      · exact field 0 4 (F k).lowest (by decide) 4 (by decide) (by
          change ((F k).bit + (F k).lowest * 2 ^ 32) >>> 32 % 2 ^ 32 = _
          rw [Nat.shiftRight_eq_div_pow]
          omega)
      · exact field 1 4 (F k).votes (by decide) 0 (by decide) (by
          change ((F k).votes + (F k).always * 2 ^ 32) >>> 0 % 2 ^ 32 = _
          rw [Nat.shiftRight_zero]
          omega)
      · exact field 1 4 (F k).always (by decide) 4 (by decide) (by
          change ((F k).votes + (F k).always * 2 ^ 32) >>> 32 % 2 ^ 32 = _
          rw [Nat.shiftRight_eq_div_pow]
          omega)
      · exact field 2 8 btcdRV64StarterTableBase.toNat (by decide) 0 (by decide) rfl
      · have cell := field 3 8 (0x0f001550 + 80 * k) (by decide) 0 (by decide) (by
          change (0x0f001550 + 80 * k) >>> 0 % 2 ^ 64 = _
          rw [Nat.shiftRight_zero]
          omega)
        have addr : BitVec.ofNat 64 (0x0f001550 + 80 * k) =
            voteBase + BitVec.ofNat 64 (1104 + 40 * (2 * k)) := by
          rw [show 0x0f001550 + 80 * k = 0x0f001100 + (1104 + 40 * (2 * k)) by omega,
            BitVec.ofNat_add]
        change TimerAt simple S' (readLE S'.start (_ + BitVec.ofNat 64 (8 * 3 + 0)) 8) _ _
        rw [cell, addr]
        refine timer (2 * k) (by omega) _ ?_ (times k lt).1
        rw [Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide)]
      · exact field 4 8 btcdRV64EnderTableBase.toNat (by decide) 0 (by decide) rfl
      · have cell := field 5 8 (0x0f001578 + 80 * k) (by decide) 0 (by decide) (by
          change (0x0f001578 + 80 * k) >>> 0 % 2 ^ 64 = _
          rw [Nat.shiftRight_zero]
          omega)
        have addr : BitVec.ofNat 64 (0x0f001578 + 80 * k) =
            voteBase + BitVec.ofNat 64 (1104 + 40 * (2 * k + 1)) := by
          rw [show 0x0f001578 + 80 * k = 0x0f001100 + (1104 + 40 * (2 * k + 1)) by omega,
            BitVec.ofNat_add]
        change TimerAt simple S' (readLE S'.start (_ + BitVec.ofNat 64 (8 * 5 + 0)) 8) _ _
        rw [cell, addr]
        refine timer (2 * k + 1) (by omega) _ ?_ (times k lt).2
        rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
    · rw [start_]
      exact word 440 8 _ (by decide) (by decide) (by decide) rfl
    · rw [start_]
      exact word 448 8 _ (by decide) (by decide) (by decide) rfl
    · intro k lt
      rw [start_]
      have here : 0x0f0012d0#64 + BitVec.ofNat 64 (8 * k) =
          voteBase + BitVec.ofNat 64 (464 + 8 * k) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      rw [here]
      refine word _ 8 _ (by omega) (by omega) (by omega) ?_
      rw [show (464 + 8 * k) / 8 = 58 + k by omega, show (464 + 8 * k) % 8 = 0 by omega]
      change (voteWord F period threshold (58 + k) >>> 0) % 2 ^ 64 = 0x0f001300 + 16 * k
      rw [Nat.shiftRight_zero]
      interval_cases k <;> rfl
  have empty : MapsAt simple states N (fun k => [(N.p k, 8)]) m' ds := by
    refine ⟨free, fun k lt => ⟨∅, ⟨?_, ?_⟩⟩, fun s => ?_, fun k lt => ?_, fun k lt j lt' ne => ?_⟩
    · have nil : readLE m' (BitVec.ofNat 64 (0x0f001300 + 16 * k)) 8 = 0#64 := by
        have here : BitVec.ofNat 64 (0x0f001300 + 16 * k) =
            voteBase + BitVec.ofNat 64 (512 + 16 * k) := by
          rw [show 0x0f001300 + 16 * k = 0x0f001100 + (512 + 16 * k) by omega, BitVec.ofNat_add]
        rw [here]
        refine word _ 8 0 (by omega) (by omega) (by omega) ?_
        rw [show (512 + 16 * k) / 8 = 64 + 2 * k by omega,
          show (512 + 16 * k) % 8 = 0 by omega]
        interval_cases k <;> rfl
      exact ⟨.head _, [], nil, rfl⟩
    · exact fun b s look => by simp at look
    · rw [ds_]
      simp only [List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
      refine or_congr Iff.rfl ⟨fun ⟨j, lt, eq⟩ => ⟨j, lt, eq.symm⟩, fun ⟨j, lt, eq⟩ =>
        ⟨j, lt, eq.symm⟩⟩
    · change Away (voteBase + 40#64, 4) [(BitVec.ofNat 64 (0x0f001300 + 16 * k), 8)]
      interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceAdd] <;> region
    · refine List.forall_mem_singleton.mpr ?_
      change Away (BitVec.ofNat 64 (0x0f001300 + 16 * k), 8)
        [(BitVec.ofNat 64 (0x0f001300 + 16 * j), 8)]
      interval_cases k <;> interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd] <;>
        first | omega | region
  have small : N.Small := by
    refine ⟨{hashKey h.hash}, fun H some => ?_, (Finset.card_singleton _).le⟩
    change oneTree h H ≠ [] at some
    rw [oneTree] at some
    split at some
    · next same => exact Finset.mem_singleton.mpr (same ▸ rfl)
    · exact absurd rfl some
  have here : N.Known [h] := fun s x t eq => by
    have length := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at length
    obtain rfl : s = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : h = x := by simpa using eq
    exact ite_eq_left rfl
  have code : VoteInput simple S' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [start_]
      exact voting.code still
    all_goals intro k; exact e.within (by first
      | exact voting.jumps k | exact voting.votes k | exact voting.header k
      | exact voting.index k | exact voting.work k | exact voting.time k)
  have period_zero : N.size / N.period = 0 := Nat.div_eq_of_lt (show 1 < period by omega)
  have view := deploymentStates (N := N) (PeriodLibs.more periods e) code site window forksAt
    two
    (by rw [period_zero]; decide) small
  have cost : (deploymentView simple states N).cost =
      simple.fee + periodCost simple states 0 1 := by
    change simple.fee + periodCost simple states (N.size / N.period) N.size = _
    rw [period_zero]
  have deep : (deploymentView simple states N).deep = simple.deep + 1264 := rfl
  have nat : (r 12).toNat = fork := by
    rw [r12, BitVec.toNat_ofNat]
    omega
  have result := view.state r m' ds [h] r10 (r11 ▸ e.chain chain) here (by omega)
    ⟨_, empty⟩ (by
      rw [deep, cost]
      exact { start with room := le_trans (by decide) start.room }) able call.spill
  rw [cost] at result
  refine ⟨simple, S', r, m', ds, r11 ▸ e.chain chain, r12, result.mono fun t back =>
    { back with out := ?_ }⟩
  obtain ⟨error, on, _⟩ := back.out
  refine ⟨error, on.trans ?_⟩
  change (F (r 12).toNat).state period threshold [h] = .active ↔ _
  rw [nat]

end BtcLean.Impl.ISA.RV64.Chain.Model
