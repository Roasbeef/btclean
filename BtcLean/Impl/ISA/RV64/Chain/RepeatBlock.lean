import BtcLean.Consensus.Bip30
import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.HashWords

/-!
  # The two exceptions of BIP30 in Core on RV64

  Two blocks of the main chain repeat the coinbase of an earlier block.
  `IsBIP30Repeat` compares the height and the hash of a block with theirs.

  Checked claims:
  * `leads_isBip30Repeat`: the function returns one for these two blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {e : Word × BlockHeader} {rest : Branch}

/-- The constant with the two hashes. -/
abbrev RepeatHashes (p : Permissions) (m : Memory) : Prop :=
  Constant p coreRV64RepeatHashesBase coreRV64RepeatHashes m

/-- The constant survives changes of writable bytes. -/
theorem RepeatHashes.frozen {heap : Memory} (h : RepeatHashes p m) (keep : Frozen p m heap) :
    RepeatHashes p heap := Constant.frozen h keep

private theorem part (table : RepeatHashes p m) (x : Hash256) (o : Nat) (fit : o + 32 ≤ 64)
    (same : ∀ i : Fin 32, coreRV64RepeatHashes[o + i.val]! =
      (x.bytes.getD i.val 0).toBitVec) :
    Spells (9685864#64 + BitVec.ofNat 64 o) x.bytes m := by
  intro i lt
  have size : i < 32 := by rwa [Hash256.bytes, Hash256.length_val] at lt
  have byte := table.bytes (o + i) (Nat.lt_of_lt_of_le (by omega : o + i < 64) (by decide))
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine byte.trans ((same ⟨i, size⟩).trans ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]

/-- The two hashes in the constant. -/
private theorem hashes (table : RepeatHashes p m) :
    Spells 9685864#64 ChainParams.bip30RepeatHash91842.bytes m ∧
      Spells 9685896#64 ChainParams.bip30RepeatHash91880.bytes m :=
  ⟨part table _ 0 (by decide) (by decide), part table _ 32 (by decide) (by decide)⟩

/-- The function has returned `v`. -/
private abbrev Told (r : Nat → Word) (m : Memory) (v : Word) : State → Prop :=
  Returned ⟨coreRV64IsBIP30RepeatBase, r, m⟩ [(r 2 - 4256#64, 4256)] fun q _ => q 10 = v

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {u : Nat → Word} {heap : Memory} {v : Word} (host : Host p lib cell heap)
    (code : Linked p CoreConnectRV64.image heap) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4256#64, 4256)) (u2 : u 2 = r 2 - 160#64)
    (u8 : u 8 = cell) (kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
    (sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8)
    (changes : Changes [(r 2 - 4256#64, 4256)] m heap) (u10 : u 10 = v) :
    Leads p lib ⟨coreRV64IsBIP30RepeatBase + 44#64, u, heap⟩ (Told r m v) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .isBIP30Repeat
  rv_run code'
  rv_run code'
  rv_return

private theorem first_iff {h : Hash256} : ChainParams.mainnet.IsBip30Repeat 91842 h ↔
    h = ChainParams.bip30RepeatHash91842 := by
  simp [ChainParams.IsBip30Repeat, ChainParams.mainnet]

private theorem second_iff {h : Hash256} : ChainParams.mainnet.IsBip30Repeat 91880 h ↔
    h = ChainParams.bip30RepeatHash91880 := by
  simp [ChainParams.IsBip30Repeat, ChainParams.mainnet]

set_option hygiene false in
/-- The end of the function with the result zero. -/
local macro "no" proof:term:max : tactic => `(tactic| (
  rw [ite_eq_right $proof]
  rv_run code' 44
  refine finish (cell := cell) host code link stack ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact))

set_option hygiene false in
/-- The end of the function with the result one. -/
local macro "yes" proof:term:max : tactic => `(tactic| (
  rw [ite_eq_left $proof]
  rv_run code' 44 116
  rv_run code' 44
  refine finish (cell := cell) host code link stack ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact))

set_option maxRecDepth 65536 in
/-- `IsBIP30Repeat` of the block at A0 returns one if the block is one of the
two exceptions. -/
theorem leads_isBip30Repeat (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (table : RepeatHashes p m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4256#64, 4256))
    (entry : EntryAt p (r 10) e.2 rest m) :
    Leads p lib ⟨coreRV64IsBIP30RepeatBase, r, m⟩
      (Returned ⟨coreRV64IsBIP30RepeatBase, r, m⟩ [(r 2 - 4256#64, 4256)] fun q _ =>
        q 10 = if ChainParams.mainnet.IsBip30Repeat rest.length e.2.hash then 1#64 else 0#64) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host'
  obtain ⟨⟨shown, fixed⟩, -, -, small, ⟨b, pointer, ⟨given, room, spells⟩⟩, -, -, height, -⟩ :=
    entry
  have ⟨hash1, hash2⟩ := hashes table
  have tableShown : Shown p.readable 8 (9685864#64, 64) := table.given.shown
  have tableFixed : Fixed p.writable (9685864#64, 64) := table.given.fixed
  obtain ⟨shown', fixed'⟩ := given
  rw [show e.2.hash.bytes.length = 32 from e.2.hash.length_val] at shown' fixed'
  have live : b ≠ 0#64 := host.live (by region)
  have code' := code .isBIP30Repeat
  rv_run code' 44
  rw [narrow_ofNat, signed_small small]
  refine leads_branch (fun first => ?_) fun next => ?_
  · have first : rest.length = 91842 := (ofNat_same (by omega) (by decide)).mp first
    rw [first]
    simp only [first_iff, hash_words spells hash1, addLiterals]
    rv_run code' 44
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    rv_run code' 44
    rv_call leads_copy (be := 8) with q heap changes ⟨v10, copy⟩
    have code' := code .isBIP30Repeat
    rv_run code' 44 114 116
    refine leads_branch (fun h1 => ?_) fun other => ?_
    swap
    · no (fun all => other all.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h2 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h3 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.2.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h4 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.2.2)
    yes ⟨h1, h2, h3, h4⟩
  have next : rest.length ≠ 91842 := fun eq => next (congrArg (BitVec.ofNat 64) eq)
  rv_run code' 44
  refine leads_branch (fun second => ?_) fun last => ?_
  · have second : rest.length = 91880 := (ofNat_same (by omega) (by decide)).mp second
    rw [second]
    simp only [second_iff, hash_words spells hash2, addLiterals]
    rv_run code' 44
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    rv_run code' 44
    rv_call leads_copy (be := 8) with q heap changes ⟨v10, copy⟩
    have code' := code .isBIP30Repeat
    rv_run code' 44 114 116
    refine leads_branch (fun h1 => ?_) fun other => ?_
    swap
    · no (fun all => other all.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h2 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h3 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.2.1)
    rv_run code' 44 114 116
    refine leads_branch (fun h4 => ?_) fun other => ?_
    swap
    · no (fun all => other all.2.2.2)
    yes ⟨h1, h2, h3, h4⟩
  have last : rest.length ≠ 91880 := fun eq => last (congrArg (BitVec.ofNat 64) eq)
  have none : ¬ChainParams.mainnet.IsBip30Repeat rest.length e.2.hash := by
    simp [ChainParams.IsBip30Repeat, ChainParams.mainnet, next, last]
  rw [ite_eq_right none]
  refine finish (cell := cell) host code link stack ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
