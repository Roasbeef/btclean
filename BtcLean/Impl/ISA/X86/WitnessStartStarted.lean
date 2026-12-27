import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.X86.WitnessStartFinishes
import BtcLean.Impl.ISA.X86.WitnessStartGiven

/-!
  # verifyWitnessProgram has returned nil on x86-64

  Checked claims:
  * `delivers`: from a script that parses the function returns nil exactly if no item
    of its stack is too long. Then the script and its stack are in place.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Loose Rows ScriptAt Witnessed loose_kept)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Engine Image)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site}
  {sp g link vm main wit cap text : Word} {depth d fee cost room : Nat} {I K : Word → Prop}
  {start first : Memory} {s : State} {v : Setup} {items front rest : List Item}
  {script program : List UInt8}

/-- The function returned nil. The list of scripts at `new` has room for `limit` scripts,
and the script is its last entry. The main stack holds the items `rest`. The bytes `J`
were free at the entry, or they are in the free row of the old list. -/
structure Started (p : Permissions) (H : GoHeap) (I J : Word → Prop) (vm main : Word) (v : Setup)
    (new : Word) (limit : Nat) (text : Word) (room : Nat) (script : List UInt8) (rest : List Item)
    (first m : Memory) : Prop where
  /-- The words of the engine. -/
  fields : Holds m vm (({ v with
    list := new, count := v.count + 1, limit := limit, items := rest.length } : Setup).fields main)
  /-- The new inputs. -/
  fresh : ∀ x, J x → H.live m x ∧ (¬H.live first x ∨ ∃ r ∈ v.rows, Hits r x)
  /-- The script. -/
  entry : ScriptAt p (fun x => I x ∨ J x) m new v.count text room script
  /-- The rows of the main stack. -/
  rows : Rows m main rest
  /-- Its items. -/
  items : ∀ x ∈ rest, x.At p I m

/-- From the return of checkScriptParses to the answer. The set `K` has the bytes of a
script that is not an input. -/
theorem delivers (site : c = short ∨ c = long) (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start) (needs : StackNeeds p lib H d I start)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (c.slice text (word room) script.length (spilled vm wit cap link items.length)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word c.parsed) sp g s) (r0 : s.regs 0 = 0)
    (G : Given p I s.mem wit v program items) (few : rest.length ≤ 1000)
    (free : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem) (split : items = front ++ rest)
    (less : front.length = c.less)
    (rich : listCost H rest.length ≤ H.room s.mem)
    (place : Source p H ⟨sp, depth, layout.top⟩ s.mem text script.length)
    (apart : Clear (v.writes vm main) text script.length)
    (stored : Stored text script s.mem) (input : ∀ i, i < script.length →
      I (text + word i) ∨ K (text + word i))
    (size : script.length ≤ room ∧ room < 2 ^ 63 ∧ script.length < 2 ^ 31)
    (fresh : ∀ x, K x → H.live s.mem x ∧ ¬H.live first x) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout (v.writes vm main) sp g depth I start first [(384, 8, link)]
        (cost + listCost H rest.length) t.mem ∧
      ((t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length) ∨
        (t.regs 0 = 0 ∧ (∀ x ∈ rest, x.bytes.length ≤ 520) ∧
          ∃ new limit, Started p H I (fun x => K x ∨ Hits (new + word (24 * v.count), 24) x) vm main
            v new limit text room script rest first t.mem))) s := by
  refine (finishes site image code calls error needs b.rebase e deep canonical run r0 G.some'
    G.space G.lined free G.old G.witness split less few G.few.2 rich).mono
    fun t ⟨run, b2, out⟩ => ⟨run, b.join b2, ?_⟩
  rcases out with bad | ⟨nil, all, rows, new, limit, e2, header, row⟩
  · exact .inl bad
  have low : Witnessed p I s.mem wit rest := (split ▸ G.witness).below
  have grown := b2.effect.grown
  have later : ∀ x, K x → H.live t.mem x := fun x mem => grown.live x (fresh x mem).1
  refine .inr ⟨nil, all, new, limit, e2.fields, fun x mem => ?_,
    ⟨row.lined, ⟨⟨row.own.read.1, fun i lt => ⟨row.own.read.2 i lt, .inr (.inr (hits_offset lt))⟩⟩,
      header⟩, size, ?_⟩, rows, fun x mem => ?_⟩
  · rcases mem with mem | hit
    · exact ⟨later x mem, .inl (fresh x mem).2⟩
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine ⟨(row.own.safe.2 i lt).live, row.fresh.imp (fun new was => ?_) fun mem => ⟨_, mem, hit⟩⟩
    exact new i lt (b.effect.grown.live _ was)
  · exact ⟨⟨place.1.1, fun i lt => ⟨place.1.2 i lt, (input i lt).imp_right .inl⟩⟩,
      b2.string place apart stored⟩
  · have one := low.bytes x mem
    refine Loose.short (loose_kept one fun y mem => ⟨mem, ?_⟩) (all x mem)
    exact (b2.kept.frame.same y mem).trans (b.kept.frame.same y mem).symm

end BtcLean.Impl.ISA.X86.WitnessStart
