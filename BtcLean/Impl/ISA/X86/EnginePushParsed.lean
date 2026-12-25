import BtcLean.Impl.ISA.X86.EnginePushLoop

/-!
  # The x86-64 P2SH path through both constructor parses

  The engine already exists during the push-only scan. Its
  allocation must miss the parser frame before the constructor
  even requests the script-pair allocation. Once the pair exists,
  the same separation suffices for both parser calls.

  Checked claims:
  * With P2SH enabled, a matching locking script and a bounded,
    push-only unlocking script, the checked constructor reaches
    assignment at +1316 after two successful allocations.
  * The marker is still one, both script headers are intact and
    both scripts have passed the linked parser.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {live : Word → Prop}
  {sp fs : Word} {sig pk : List UInt8} {respond : State → Option State}

/-- A complete matching pair with a push-only unlocking script
passes the active P2SH check and both linked parser calls. The
engine reaches assignment with its P2SH marker set. CLEANSTACK,
SIGPUSHONLY and the write barrier are off. -/
theorem parseScriptsHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true) :
    ∃ vm pair t, ViaPair p live respond sp fs vm pair r f m t ∧
      ParsedWith (fun heap => Marked heap vm r) p live sp fs vm pair m r e.script
        (word sig.length) e.cap t ∧ readLE t.mem (vm + 82) 1 = 1 := by
  have pkOk : pk.length ≤ 10000 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [hash.1.1.1]
    decide
  obtain ⟨vm, t, path, marked⟩ :=
    requestScriptsHash env e clean push active stack lo hi runtime.1
      (fun ptr u call => by simpa using (engine ptr u call).clear.2.1.storeField 0 248 (by decide))
      free image scanner first second size hash (by omega) valid
  obtain ⟨pair, u, secondPath, loop⟩ := marked.toLoop env (runtime.2 vm t path)
  have both : ViaPair p live respond sp fs vm pair r f m u := ⟨t, path, secondPath⟩
  obtain ⟨_, v, trace, done⟩ := loop.parseMarked env free (engine vm t path) (array vm pair u both)
    image first second size bound pkOk
  refine ⟨vm, pair, v, both.append trace, done, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, init, _⟩ := done
  exact init.marker

end BtcLean.Impl.ISA.X86.NewEngine
