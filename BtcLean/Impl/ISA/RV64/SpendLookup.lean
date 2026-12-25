import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.SpendWorld

/-!
  # The lookup of the spent output with a concrete runtime on RV64

  With a fetcher, NewEngine asks the runtime for a table and the fetcher for the
  output of the signed input. The library of simple functions answers both
  calls. Its fetcher is itself the output that it returns.

  Checked claims:
  * The runtime allocates the table, and the fetcher returns its receiver.
  * After every return of NewEngine the table lies in the arena, and the
    premises of the opcode loop hold.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (World)
open BtcLean.Impl.ISA.RV64.FetchPrevOut
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)

/-- The method table of a fetcher with four words, and after it the spent output
with its amount and its locking script of `size` bytes. The method is the fourth
word. -/
def fetcherWords (amount : UInt64) (size : Word) : List Word :=
  [0, 0, 0, fetchBase, amount.toBitVec, 0x40020000, size, size]

/-- The bytes of the fetcher. -/
def fetcherBytes (amount : UInt64) (size : Word) : List UInt8 :=
  (Pinned.words (fetcherWords amount size)).toList.map UInt8.ofBitVec

/-- The fetcher has 64 bytes. -/
theorem fetcherBytes_length (amount : UInt64) (size : Word) :
    (fetcherBytes amount size).length = 64 := by
  rw [fetcherBytes, List.length_map, Array.length_toList]
  exact Pinned.words_size

/-- These bytes hold the words. -/
theorem fetcher_octets (amount : UInt64) (size : Word) :
    octets (fetcherBytes amount size) = Pinned.words (fetcherWords amount size) := by
  simp [octets, fetcherBytes, Function.comp_def]

variable {unlocking locking : List UInt8} {wit : Wit} {K : Word → Prop} {room : Nat}
  {vm pair main alt script cap sp g n q obj row ver size : Word} {r : Nat → Word} {m : Memory}
  {s t u start stop : State}

/-- The frame of the lookup is high enough for the runtime. -/
theorem lookup_high : arena.floor ≤ (NewEngine.lookup old).toNat ∧
    (NewEngine.lookup old).toNat + 296 ≤ 2 ^ 64 := by decide

private theorem table_plan (call : FetchPrevOut.TableCall access sp g n s) :
    plan arena s = (8 * n.toNat, ret s (arena.top s.mem) 0 0
      (arena.take s.mem (8 * n.toNat) fun _ => 0)) :=
  plan_slice call.pc (by
    rw [call.type, call.size.2, show width btcdRV64TxOutPointerTypeBase = 8 by decide])

/-- The library answers the request for a table. -/
theorem table_runtime (h : Stage K room start.mem)
    (high : arena.floor ≤ sp.toNat ∧ sp.toNat + 296 ≤ 2 ^ 64) (some_ : 0 < n.toNat)
    (left : arena.strict.charge (8 * n.toNat) ≤ room) :
    GivesTable access K respond start sp g n := by
  intro s path call
  have now := h.run path
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now
    (Nat.mul_pos (by decide) some_) left high
  exact ⟨_, respond_plan (table_plan call) (left.trans now.room), done.back, done.fresh⟩

/-- After the table was returned, it is in use. -/
theorem table_stage (h : Stage K room start.mem)
    (high : arena.floor ≤ sp.toNat ∧ sp.toNat + 296 ≤ 2 ^ 64) (some_ : 0 < n.toNat)
    (left : arena.strict.charge (8 * n.toNat) ≤ room)
    (via : ViaTable access K respond sp g n q start stop) :
    Within q (8 * n.toNat) ∧ Stage (withObject K q (8 * n.toNat))
      (room - arena.strict.charge (8 * n.toNat)) stop.mem := by
  obtain ⟨s, t, path, call, answer, -, rfl, -, rest⟩ := via
  have now := h.run path
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now
    (Nat.mul_pos (by decide) some_) left high
  obtain rfl := Option.some.inj
    (answer.symm.trans (respond_plan (table_plan call) (left.trans now.room)))
  exact ⟨done.within, done.stage.run rest⟩

private theorem fetch_reply (pc : s.pc = fetchBase) :
    respond s = some (ret s (s.regs 10) 0 0 s.mem) := by
  have eq : plan arena s = (0, ret s (s.regs 10) 0 0 s.mem) := by
    simp (decide := true) [plan, pc]
  have fits : Fits arena s := by
    unfold Fits
    rw [eq]
    exact ⟨by change 8 * ((0 + 7) / 8) ≤ _; exact Nat.zero_le _, .inl fun _ _ => rfl⟩
  rw [respond, ite_eq_left fits, eq]

/-- The fetcher returns its receiver. -/
theorem fetch_runtime : GivesOutput access K respond m start sp g fetchBase obj row obj := by
  intro s _ call
  exact ⟨_, fetch_reply (call.pc.trans (by decide)), ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, call.self⟩

/-- The call of the fetcher changes no memory. -/
theorem fetch_stage (h : Stage K room start.mem)
    (via : ViaFetch access K respond m sp g fetchBase obj row q start stop) :
    Stage K room stop.mem := by
  obtain ⟨s, t, path, call, answer, -, -, rest⟩ := via
  obtain rfl := Option.some.inj (answer.symm.trans (fetch_reply (call.pc.trans (by decide))))
  have now := h.run path
  exact Stage.run (s := ret s (s.regs 10) 0 0 s.mem) now rest

/-- What the lookup must keep is in use. -/
theorem lookup_stage (start : Stage Live 0x800000 m)
    (via : ViaStacks access Live respond old vm pair main alt r m s) :
    Stage (duringLookup Live old vm pair main alt) 0x7f0100 s.mem := by
  obtain ⟨-, -, -, stage⟩ := placed_all start via .refl
  have high {x : Word} (held : Held (NewEngine.lookup old) x) : 0x20000000 ≤ x.toNat := by
    have := x.isLt
    unfold Held at held
    rw [BitVec.toNat_sub, show (NewEngine.lookup old).toNat = 0x200fff80 by decide] at held
    omega
  refine ⟨fun x k => k.elim (stage.live x) fun held => ?_,
    fun x k => k.elim (stage.user x) fun held mine => ?_, stage.room⟩
  · change x.toNat < 0x10000100 + _ ∨ 0x10000100 + 8 * 0x100000 ≤ x.toNat
    have := high held
    exact .inr (by omega)
  · have := record_cells mine
    have := high held
    omega

/-- The premises of Execute hold after every return of NewEngine that used the
fetcher, for a transaction with one input. -/
theorem world_fetched (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (valid : Spend.Parses unlocking) (first : r 14 = 0)
    (ret : ReturnedFetched access Live respond old vm pair main alt r (mem unlocking locking wit)
      script cap ver size 1 row fetchBase obj q s) :
    World access arena.strict (fun x => Input x ∨ Inner pair 48 x ∨
        Inner (NewEngine.cell r q) 8 x) s.mem old thread vm pair main 0x10000 ∧
      0x7f0000 ≤ arena.strict.room s.mem := by
  obtain ⟨before, u, last, called, table, fetched, -, step, ok, -⟩ := ret
  have cell : NewEngine.cell r q = q := by
    rw [NewEngine.cell, first]
    simp
  rw [cell]
  obtain ⟨vmIn, pairIn, mainIn, -⟩ := placed_all (started one two) called .refl
  have fresh : Allocated access (duringLookup Live old vm pair main alt) (NewEngine.lookup old) q
      (8 * (1 : Word).toNat) := by
    obtain ⟨-, -, -, -, -, -, -, fresh, -⟩ := table
    exact fresh
  obtain ⟨inside, stage⟩ := table_stage (lookup_stage (started one two) called) lookup_high
    (by decide) (by change 8 * _ ≤ _; decide) table
  have final := (fetch_stage stage fetched).run (.tail .refl step)
  have apart {b : Word} {k : Nat} (held : ∀ i, i < k →
      duringLookup Live old vm pair main alt (b + BitVec.ofNat 64 i)) : DisjointRead b k q 8 := by
    intro i hi
    by_contra! hit
    refine fresh.1.2.2.2 i hi ?_
    rw [← ScriptHash.inner_at (o := b) (q + BitVec.ofNat 64 i)]
    exact held _ hit
  refine ⟨world_with one two valid vmIn pairIn mainIn (final.sub fun x held => ?_)
    (fun x own => ?_) ok, final.room.trans' (by change _ ≤ 0x7f0100 - 8 * _; decide)⟩
  · rcases held with held | inner | inner
    · exact .inl (.inl (.inl held))
    · exact .inl (.inl (.inl (.inl (.inr ⟨_, inner, (ScriptHash.inner_at x).symm⟩))))
    · exact .inr ⟨_, inner, (ScriptHash.inner_at x).symm⟩
  · rcases own with inner | inner
    · exact pair_extra pairIn ok x inner
    · exact ⟨q, 8, inside, inner, apart fun i hi => .inl (.inl (.inl (.inl (.inr ⟨i, hi, rfl⟩)))),
        apart fun i hi => .inl (.inl (.inr ⟨i, hi, rfl⟩))⟩

end BtcLean.Impl.ISA.RV64.Example
