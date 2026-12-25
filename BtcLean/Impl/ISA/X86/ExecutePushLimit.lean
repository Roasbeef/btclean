import BtcLean.Impl.ISA.X86.ExecutePushLoop
import BtcLean.Impl.ISA.X86.ExecutePushResult

/-!
  # The last legal and first excessive x86-64 stack depths

  A 1,003-slot array has room for the 1,001st push. The linked
  check for aggregate depth occurs only after dispatch. Retain
  both states so the last iteration starts from a legal stack.

  Checked claims:
  * Execute reaches depth 1,000 with exactly one encoded push left.
  * Step then dispatches that token and reaches the depth comparison
    again with all 1,001 slices and an exhausted cursor.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

/-- The two consecutive dispatch checkpoints retain all slice
headers. Only the last token remains after the first checkpoint. -/
def ExcessPush (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (cap : Nat) (tokens : List Script.Token) (start t : State) : Prop :=
  ∃ prior token suffix u, tokens = prior ++ [token] ∧ prior.length = 1000 ∧
    Spend.PushSequence suffix [token] ∧ bytes.drop (pushWidth prior) = suffix ∧
    CheckedTrace p start u ∧
    PushStage p live m old fs vm main bp ra g data index bytes cap prior suffix u ∧
    CheckedTrace p u t ∧
    PushResult p live m old fs vm main bp ra g data index bytes cap tokens t

/-- The script selected by a returned engine pushes all 1,001
items before Step checks the aggregate depth for the last token. -/
theorem executePushLimit
    (ret : Returned p live respond old fs vm pair main alt r f m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity)
    (bound : bytes.length ≤ 10000) (seq : Spend.PushSequence bytes tokens)
    (depth : tokens.length = 1001) (ra : Word) :
    ∃ t, ExcessPush p live m old fs vm main (r 5) ra (r 14) data (if len = 0 then 1 else 0)
      bytes capacity.toNat tokens (invoke s ra) t := by
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have full : Spend.PushSequence (bytes[0] :: bytes.drop 1) tokens := by
    rw [← List.drop_eq_getElem_cons nonempty, List.drop_zero]
    exact seq
  obtain ⟨head, tail, more, rfl, read, pos, limit, later⟩ := full.read
  obtain ⟨_, _, _, _, first⟩ := firstPush ret env images image ctx code stack free apart outside
    ptr size space nonempty bound ra read (Spend.pushBounds read pos) limit
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨_, w, begin, stage⟩ := first.stage h image ctx code free clear
  have ne : more ≠ [] := List.length_pos_iff_ne_nil.mp (by simp at depth; omega)
  obtain ⟨middle, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize more.getLast ne = token at eq
  subst more
  have count : ([head] ++ middle).length = 1000 := by simp at depth ⊢; omega
  obtain ⟨u, suffix, run, _, remaining, prior⟩ :=
    stage.runUntil (more := middle) (later := [token]) h env images image ctx code free clear
      outside bound later (by rw [← List.length_append, count])
  cases suffix with
  | nil => cases remaining.nil_iff.mp rfl
  | cons op rest =>
    obtain ⟨_, _, _, pair, parsed, nz, fits, endSeq⟩ := remaining.read
    obtain ⟨rfl, rfl⟩ := List.cons.inj pair
    obtain rfl := endSeq.nil_iff.mpr rfl
    obtain ⟨_, out, trace, _, last⟩ :=
      prior.appendThrough h env images image ctx code free clear outside bound count.le parsed
        nz fits endSeq.parses
    exact ⟨out, [head] ++ middle, token, op :: rest, u, rfl, count, remaining, prior.suffix,
      begin.trans run, prior, trace, last.resultThrough seq
        (PushSpace.ofReturned (.of h) env image ctx outside) (separate clear) depth.le⟩

end BtcLean.Impl.ISA.X86.Execute
