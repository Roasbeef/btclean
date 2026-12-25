import BtcLean.Impl.ISA.X86.TapStartListed
import BtcLean.Impl.ISA.X86.WitnessStartFinishes

/-!
  # From the leaf hash of a tapscript to the return of verifyWitnessProgram on x86-64

  Checked claim: `tapFinishes`: the function copies the leaf hash to the Taproot data. It
  puts the tapscript at the end of the list of scripts and the items below it on the main
  stack. It returns nil exactly if no item is too long.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop (Rows Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Image Same engineWrites)
open BtcLean.Impl.ISA.X86.WitnessTree (entered leafed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap data room o budget a b c : Word} {depth d fee cost k len : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {v : Setup} {items front rest : List Item}
  {rs : List (Word × Nat)}

/-- A new object lies apart from the engine and from the main stack. -/
theorem new_engine {a : StackArea} {m heap : Memory} {x : Word} {n : Nat} {E : Fields}
    (e : Engine p H a I m vm main E) (new : New p H x n m heap) :
    Clear (engineWrites vm main) x n :=
  new_apart (v := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) nofun e new

/-- From the return of tapLeafHash to the return of the function. -/
theorem tapFinishes (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (calls : PayToHash.Calls p lib H d fee) (error : ErrorCode p lib H d I start)
    (needs : StackNeeds p lib H d I start)
    (b0 : Stage p H layout rs sp g depth I start first
      (leafed data (word len) room k (entered link vm wit cap)) cost s.mem)
    (sub : ∀ r ∈ engineWrites vm main, r ∈ rs)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I o 72 s.mem)
    (free : ∀ i, i < 72 → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o 72)
    (gap : Clear (engineWrites vm main) o 72) (made : TapData s.mem o budget a b c)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 3472) sp g s) (some' : v.data ≠ 0)
    (list : v.limit = 2 ∧ v.count = 2) (old : Span (Seen p I) v.list 48)
    (witness : Witnessed p I start wit items) (split : items = front ++ rest)
    (less : k - 2 = rest.length) (few : rest.length ≤ 1000) (short : v.items ≤ 1000)
    (rich : cost + listCost H rest.length ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout rs sp g depth I start first [(384, 8, link)]
        (cost + listCost H rest.length) t.mem ∧
      ((t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length) ∨
        (t.regs 0 = 0 ∧ (∀ x ∈ rest, x.bytes.length ≤ 520) ∧ Rows t.mem main rest ∧
          GoOwned p H ⟨sp, depth, layout.top⟩ I o 72 t.mem ∧ TapData t.mem o budget a b c ∧
          ShaReply.argument t.mem (o + 28) 32 = ShaReply.argument s.mem sp 32 ∧
          ∃ new, Engine p H ⟨sp, depth, layout.top⟩ I t.mem vm main
              (({ v with list := new, count := 3, limit := 4, items := rest.length } :
                Setup).tapFields main o) ∧
            RV64.NewEngine.SliceAt t.mem (new + 48) data (word len) room ∧
            New p H new 96 first t.mem ∧ new.toNat % 8 = 0 ∧
            DisjointRead new 96 o 72))) s := by
  unfold listCost at rich ⊢
  refine .block (leaves b0 e own free apart made code image.user (by omega) run list.1 list.2)
    fun t0 ⟨m0, b1, e1, own1, made1, hash, at0, r0, size, type⟩ => ?_
  have left0 := b1.effect.grown.room
  refine (tapListed image code calls.grows ⟨b1.kept, .refl⟩ e1 (by omega) at0 r0 size type
    (input_apart b1.kept e1 old).1 (by omega)).bind
    fun t1 ⟨m1, new, b2, e2, at1, args, header, fresh, even⟩ => ?_
  change Served p lib _ t1
  rw [less] at args
  have low : Witnessed p I start wit rest := (split ▸ witness).below
  have low1 := low.kept fun x mem => ⟨mem, b2.kept.frame.same x mem⟩
  obtain ⟨copy, clear⟩ := input_apart b2.kept e2 low1.table
  have left1 := b2.effect.grown.room
  refine (fills (old := v.items) (first := m1) (cost := 0) image needs ⟨b2.kept, .refl⟩ e2
    ⟨by field_mem, by field_mem, by field_mem⟩ rfl (of_decide_eq_true rfl) deep (by decide) at1 args
    few short copy (fun r mem => clear r (List.mem_append_left _ mem))
    (clear _ (List.mem_append_right _ (.head _))) (by omega)).bind
    fun t2 ⟨run2, b3, e3, copies⟩ => ?_
  change Served p lib _ t2
  have left2 := b3.effect.grown.room
  have rows2 := rows_copied low1.rows copies
  replace e3 : Engine p H ⟨sp, depth, layout.top⟩ I t2.mem vm main
      (({ v with list := new, count := 3, limit := 4, items := rest.length } :
        Setup).tapFields main o) := e3
  refine .block (tapReads (b3.kept.forget (l' := [(392, 8, vm), (384, 8, link)]) fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> field_mem) e3 code image.user (by omega) run2 some' few)
    fun t3 ⟨at2, r⟩ => ?_
  refine (tested image code calls error b3.kept e3 ⟨by field_mem, by field_mem⟩ (by field_mem)
    (of_decide_eq_true rfl) (by omega) canonical at2 r few rows2
    (fun x mem => lt_of_le_of_lt (low1.bytes x mem).2.2.1 (low1.bytes x mem).2.2.2)
    (by omega)).mono fun t4 ⟨run3, k4, out⟩ => ?_
  have later := (b2.join b3).turn k4
  have place : Source p H ⟨sp, depth, layout.top⟩ m0 o 72 := .owned own1
  have still := (later.far place gap).2
  refine ⟨run3, ?_, ?_⟩
  · have total := b1.join (later.widen sub)
    rwa [show cost + (H.charge 96 + (0 + H.charge 24) + (H.charge (24 * rest.length) + H.charge 24))
      = cost + (H.charge 96 + H.charge 24 + (H.charge (24 * rest.length) + H.charge 24)) by omega]
      at total
  rcases out with ⟨nil, all⟩ | bad
  swap
  · exact .inl bad
  have grown := (b3.turn k4).effect.grown
  refine .inr ⟨nil, all, rows2.copied fun j lt y mem => ?_, own1.after later.effect.grown,
    made1.kept still, ?_, new, e3.kept k4, ?_, ⟨fresh.read, fresh.write,
      fun i lt was => fresh.free i lt (b1.effect.grown.live _ was),
      fun i lt => grown.live _ (fresh.live i lt)⟩, even, own1.miss fresh.free⟩
  · have own : Source p H ⟨sp, depth, layout.top⟩ t2.mem (main + word (24 * j)) 24 :=
      PayToHash.part_source (.owned e3.table) (24 * j) 24 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact k4.load own 0 8 (by decide)
    · exact k4.load own 8 8 (by decide)
    · exact k4.load own 16 8 (by decide)
  · refine Eq.trans (b := ShaReply.argument m0 (o + 28) 32) ?_ ?_
    · exact later.effect.argument (place.2.1.field 28 32 (by decide)) fun r mem =>
        ((List.mem_append.mp mem).elim (gap r)
          (later.kept.clear place r)).field 28 32 (by decide)
    unfold ShaReply.argument
    exact congrArg List.ofFn (funext fun i => congrArg UInt8.ofBitVec (hash i i.isLt))
  have there : Source p H ⟨sp, depth, layout.top⟩ m1 (new + 48) 24 :=
    .owned (PayToHash.part_owned (fresh.owned b1.kept.frame) 48 24 (by decide))
  have far : Clear (engineWrites vm main) (new + 48) 24 := fun r mem =>
    (new_engine e1 fresh r mem).field 48 24 (by decide)
  have same := ((b3.turn k4).far there far).2
  have := Same.header (k := 0) same (by decide)
    (by rwa [show new + 48 + word (24 * 0) = new + 48 from BitVec.add_zero _])
  rwa [show new + 48 + word (24 * 0) = new + 48 from BitVec.add_zero _] at this

end BtcLean.Impl.ISA.X86.WitnessStart
