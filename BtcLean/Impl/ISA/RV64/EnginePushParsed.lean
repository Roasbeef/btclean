import BtcLean.Impl.ISA.RV64.EnginePushLoop

/-!
  # The RV64 P2SH path through both constructor parses

  The engine already exists during the push-only scan. Its
  allocation must miss the parser frame before the constructor
  even requests the script-pair allocation. Once the pair exists,
  the same separation suffices for both parser calls.

  Checked claims:
  * With P2SH enabled, a matching locking script and a bounded,
    push-only unlocking script, the checked constructor reaches
    assignment at +1006 after two successful allocations.
  * The marker is still one, both script headers are intact and
    both scripts have passed the linked parser.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {live : Word → Prop}
  {sp : Word} {sig pk : List UInt8} {respond : State → Option State}

/-- A complete matching pair with a push-only unlocking script
passes the active P2SH check and both linked parser calls. The
engine reaches assignment with its P2SH marker set. CLEANSTACK,
SIGPUSHONLY and the write barrier are off. -/
theorem parseScriptsHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200)
    (runtime : Objects p live respond sp r m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
      Clear sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true) :
    ∃ vm pair t, ViaPair p live respond sp vm pair r m t ∧
      ParsedWith (fun heap => Marked heap vm r) p live sp vm pair m r e.script
        (word sig.length) e.cap t ∧ readLE t.mem (vm + 82) 1 = 1 := by
  have pkOk : pk.length ≤ 10000 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [hash.1.1.1]
    decide
  obtain ⟨vm, t, path, marked⟩ :=
    requestScriptsHash env e clean push active stack runtime.1
      (fun ptr u call => (engine ptr u call).2.1)
      free image scanner first second size hash (bound.trans_lt (by decide)) valid
  obtain ⟨pair, u, secondPath, loop⟩ := marked.toLoop env (runtime.2 vm t path)
  have both : ViaPair p live respond sp vm pair r m u := ⟨t, path, secondPath⟩
  obtain ⟨v, trace, done⟩ := loop.parseMarked env free (engine vm t path) (array vm pair u both)
    image first second size bound pkOk
  refine ⟨vm, pair, v, both.append trace, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, init, _⟩ := done
  exact init.marker

end BtcLean.Impl.ISA.RV64.NewEngine
