import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMap
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey

/-!
  # The coins of btcd in memory

  A UtxoViewpoint and the coin cache have maps from outpoints to pointers. Each pointer is nil
  or points to a UtxoEntry of 40 bytes: the amount, the slice of the script, the height and one
  byte with flags. Entries belong to one map only, but the scripts are shared. No function
  changes a script.

  Checked claims:
  * `CoinsAt.same`: the coins stay while their memory does.
  * `CoinsAt.look`: what the map gives for an outpoint.
  * `CoinsAt.replace`: one entry has changed.
  * `CoinsAt.beside`: an entry does not meet the other entries.
  * `CoinsAt.add`: one outpoint has a new entry.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The flags of an entry in one byte. -/
def flagByte (e : CoinEntry) : Nat :=
  (if e.coin.provenance.coinbase then 1 else 0) + (if e.spent then 2 else 0) +
    (if e.modified then 4 else 0) + if e.fresh then 8 else 0

/-- The structure at `a` is this entry. -/
structure CoinEntryAt (G : Program) (S : Given) (m : Memory) (a : Word) (e : CoinEntry) :
    Prop where
  /-- The address is not nil. -/
  some : a ≠ 0#64
  /-- The structure can be written. -/
  cells : Owned G.p.readable G.p.writable 8 (a, 40)
  /-- The amount. -/
  amount : readLE m a 8 = BitVec.ofNat 64 e.coin.output.value.toNat
  /-- The script. -/
  script : Text G S (readLE m (a + 8#64) 8) e.coin.output.scriptPubKey.code.val
  /-- Its length. -/
  len : readLE m (a + 16#64) 8 = BitVec.ofNat 64 e.coin.output.scriptPubKey.code.val.length
  /-- The capacity of its slice. -/
  room : ∃ c, readLE m (a + 24#64) 8 = BitVec.ofNat 64 c ∧
    e.coin.output.scriptPubKey.code.val.length ≤ c ∧ c < 2 ^ 63
  /-- The height of the block. -/
  height : readLE m (a + 32#64) 4 = BitVec.ofNat 64 e.coin.provenance.height
  /-- It is a positive number of 32 bits or zero. -/
  low : e.coin.provenance.height < 2 ^ 31
  /-- The flags. -/
  flags : readLE m (a + 36#64) 1 = BitVec.ofNat 64 (flagByte e)

/-- The map at `p` has these entries. It lies in the ranges `ms`, and the entries are the
ranges `es`. The map has at most `n` keys. -/
structure CoinsAt (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat) :
    Prop where
  /-- The map. -/
  map : V.holds m p ms f n
  /-- It has the keys of the table. -/
  keys : ∀ o, f (spendKey o) = none ↔ t o = none
  /-- An entry of the table is nil if the pointer is. -/
  nils : ∀ o, f (spendKey o) = some 0#64 ↔ t o = some none
  /-- The other entries. -/
  entries : ∀ o a, f (spendKey o) = some a → a ≠ 0#64 →
    (a, 40) ∈ es ∧ ∃ e, t o = some (some e) ∧ CoinEntryAt G S m a e
  /-- No two outpoints share an entry. -/
  alone : ∀ o o' a, f (spendKey o) = some a → f (spendKey o') = some a → a ≠ 0#64 → o = o'
  /-- The entries do not meet. -/
  apart : es.Pairwise Apart
  /-- They do not meet the map either. -/
  far : ∀ s ∈ ms, Away s es

variable {G : Program} {S S' : Given} {V : CoinMapView} {m heap : Memory} {p a : Word}
  {ms es : List (Word × Nat)} {f : List (BitVec 8) → Option Word} {t : CoinTable} {n : Nat}
  {o : OutPoint} {e : CoinEntry}

/-- An entry stays while its memory does. -/
theorem CoinEntryAt.same (h : CoinEntryAt G S m a e) (same : Same (a, 40) m heap) :
    CoinEntryAt G S heap a e where
  some := h.some
  cells := h.cells
  amount := (same.read (by region)).trans h.amount
  script := by rw [same.read (by region)]; exact h.script
  len := (same.read (by region)).trans h.len
  room := by rw [same.read (by region)]; exact h.room
  height := (same.read (by region)).trans h.height
  low := h.low
  flags := (same.read (by region)).trans h.flags

/-- More inputs keep an entry. -/
theorem Extends.coinEntry (x : Extends S S') (h : CoinEntryAt G S m a e) :
    CoinEntryAt G S' m a e :=
  { h with script := x.text h.script }

/-- The coins stay while their memory does. -/
theorem CoinsAt.same (lib : CoinMapLibrary G V) (h : CoinsAt G S V m p ms es f t n)
    (one : ∀ s ∈ ms, Same s m heap) (two : ∀ s ∈ es, Same s m heap) :
    CoinsAt G S V heap p ms es f t n :=
  { h with
    map := lib.same h.map one
    entries := fun o a at_ some => by
      obtain ⟨mem, e, entry, here⟩ := h.entries o a at_ some
      exact ⟨mem, e, entry, here.same (two _ mem)⟩ }

/-- The number of keys is a bound. -/
theorem CoinsAt.grow {n' : Nat} (lib : CoinMapLibrary G V) (h : CoinsAt G S V m p ms es f t n)
    (le : n ≤ n') : CoinsAt G S V m p ms es f t n' :=
  { h with map := lib.more h.map le }

/-- More inputs keep the coins. -/
theorem Extends.coins (x : Extends S S') (h : CoinsAt G S V m p ms es f t n) :
    CoinsAt G S' V m p ms es f t n :=
  { h with
    entries := fun o a at_ some => by
      obtain ⟨mem, e, entry, here⟩ := h.entries o a at_ some
      exact ⟨mem, e, entry, x.coinEntry here⟩ }

/-- The value that the map gives for an outpoint is zero if btcd finds no entry. Otherwise it
points to the entry. -/
theorem CoinsAt.look (h : CoinsAt G S V m p ms es f t n) (o : OutPoint) :
    match t.entry o with
    | none => (f (spendKey o)).getD 0#64 = 0#64
    | some e => (((f (spendKey o)).getD 0#64), 40) ∈ es ∧
        f (spendKey o) = some ((f (spendKey o)).getD 0#64) ∧
        CoinEntryAt G S m ((f (spendKey o)).getD 0#64) e := by
  unfold CoinTable.entry
  cases at_ : f (spendKey o) with
  | none => rw [(h.keys o).mp at_]; rfl
  | some a =>
    by_cases zero : a = 0#64
    · subst zero
      rw [(h.nils o).mp at_]
      rfl
    · obtain ⟨mem, e, entry, here⟩ := h.entries o a at_ zero
      rw [entry]
      exact ⟨mem, rfl, here⟩

/-- One entry has changed. -/
theorem CoinsAt.replace (lib : CoinMapLibrary G V) (h : CoinsAt G S V m p ms es f t n)
    (at_ : f (spendKey o) = some a) (new : CoinEntryAt G S heap a e)
    (one : ∀ s ∈ ms, Same s m heap) (two : ∀ s ∈ es.erase (a, 40), Same s m heap) :
    CoinsAt G S V heap p ms es f (Function.update t o (some (some e))) n := by
  refine ⟨lib.same h.map one, fun x => ?_, fun x => ?_, fun x b look some => ?_, h.alone,
    h.apart, h.far⟩
  · by_cases eq : x = o
    · subst eq; simp [at_]
    · rw [Function.update_of_ne eq]; exact h.keys x
  · by_cases eq : x = o
    · subst eq; simpa [at_] using new.some
    · rw [Function.update_of_ne eq]; exact h.nils x
  · by_cases eq : x = o
    · subst eq
      obtain rfl := Option.some.inj (at_.symm.trans look)
      exact ⟨(h.entries x a look some).1, e, by rw [Function.update_self], new⟩
    · obtain ⟨one, e', entry, here⟩ := h.entries x b look some
      refine ⟨one, e', by rwa [Function.update_of_ne eq], here.same (two _
        ((List.mem_erase_of_ne fun same => eq ?_).mpr one))⟩
      exact h.alone x o b look (at_.trans (congrArg Option.some (Prod.mk.inj same).1.symm)) some

/-- One entry does not meet the others. -/
theorem CoinsAt.beside (h : CoinsAt G S V m p ms es f t n) (mem : (a, 40) ∈ es) :
    Away (a, 40) (es.erase (a, 40)) := by
  have symm : Std.Symm Apart := ⟨fun _ _ => Apart.symm⟩
  have all := ((List.perm_cons_erase mem).pairwise_iff (fun h => h.symm)).mp h.apart
  exact (List.pairwise_cons.mp all).1

/-- One outpoint has a new entry. The storage of the map may be new, too. -/
theorem CoinsAt.add {ms' : List (Word × Nat)} (h : CoinsAt G S V m p ms es f t n)
    (same : ∀ s ∈ es, Same s m heap)
    (map : V.holds heap p ms' (Function.update f (spendKey o) (some a)) (n + 1))
    (new : CoinEntryAt G S heap a e) (away : Away (a, 40) es)
    (far : ∀ s ∈ ms', Away s ((a, 40) :: es)) :
    CoinsAt G S V heap p ms' ((a, 40) :: es) (Function.update f (spendKey o) (some a))
      (Function.update t o (some (some e))) (n + 1) := by
  have key {x : OutPoint} (ne : x ≠ o) :
      Function.update f (spendKey o) (some a) (spendKey x) = f (spendKey x) :=
    Function.update_of_ne (fun eq => ne (spendKey_injective eq)) _ _
  have unused {x : OutPoint} : f (spendKey x) ≠ some a := fun look => by
    obtain ⟨mem, _⟩ := h.entries x a look new.some
    exact away _ mem a (by simp [Hits]) (by simp [Hits])
  refine ⟨map, fun x => ?_, fun x => ?_, fun x b look some => ?_, fun x y b one two some => ?_,
    List.pairwise_cons.mpr ⟨away, h.apart⟩, far⟩
  · by_cases eq : x = o
    · subst eq; simp
    · rw [key eq, Function.update_of_ne eq]; exact h.keys x
  · by_cases eq : x = o
    · subst eq; simpa using new.some
    · rw [key eq, Function.update_of_ne eq]; exact h.nils x
  · by_cases eq : x = o
    · subst eq
      rw [Function.update_self] at look
      obtain rfl := Option.some.inj look
      exact ⟨.head _, e, by rw [Function.update_self], new⟩
    · rw [key eq] at look
      obtain ⟨one, e', entry, here⟩ := h.entries x b look some
      exact ⟨.tail _ one, e', by rwa [Function.update_of_ne eq], here.same (same _ one)⟩
  · by_cases eq : x = o
    · by_cases eq' : y = o
      · exact eq.trans eq'.symm
      · subst eq
        rw [Function.update_self] at one
        rw [key eq', ← one] at two
        exact absurd two unused
    · rw [key eq] at one
      by_cases eq' : y = o
      · subst eq'
        rw [Function.update_self] at two
        rw [← two] at one
        exact absurd one unused
      · rw [key eq'] at two
        exact h.alone x y b one two some

/-- The coins of the map at `p` in one list of ranges. -/
def CoinsIn (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (cs : List (Word × Nat)) (t : CoinTable) (n : Nat) : Prop :=
  ∃ ms es f, cs = ms ++ es ∧ CoinsAt G S V m p ms es f t n

variable {cs : List (Word × Nat)}

/-- The coins stay while their memory does. -/
theorem CoinsIn.same (lib : CoinMapLibrary G V) (h : CoinsIn G S V m p cs t n)
    (same : ∀ s ∈ cs, Same s m heap) : CoinsIn G S V heap p cs t n := by
  obtain ⟨ms, es, f, rfl, h⟩ := h
  exact ⟨ms, es, f, rfl, h.same lib (fun s mem => same s (List.mem_append_left _ mem))
    fun s mem => same s (List.mem_append_right _ mem)⟩

/-- The number of keys is a bound. -/
theorem CoinsIn.grow {n' : Nat} (lib : CoinMapLibrary G V) (h : CoinsIn G S V m p cs t n)
    (le : n ≤ n') : CoinsIn G S V m p cs t n' := by
  obtain ⟨ms, es, f, eq, h⟩ := h
  exact ⟨ms, es, f, eq, h.grow lib le⟩

end BtcLean.Impl.ISA.RV64.Go
