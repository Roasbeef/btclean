// Runs whole spends through Bitcoin Core's own VerifyScript and prints the
// script error each one returns. Built against a Bitcoin Core v28.0 source
// tree by Tests/CoreErrorNames/run.sh; nothing here is Lean.
//
// Input (stdin), one spend per tab-separated line:
//   id, flags, scriptSig, scriptPubKey, witness, creditScriptPubKey, value,
//   spendCarriesInputs
// where flags are Core's test-data flag names joined by commas, scripts are
// hex, the witness is "N:" followed by N hex items joined by commas, and
// spendCarriesInputs is 1 when the spending transaction itself holds the
// scriptSig and witness (0: it holds empty ones, as the Lean test context does).
//
// Output (stdout): the input line with one more column, the name of the
// ScriptError (the script_error.h enumerator without its SCRIPT_ERR_ prefix).
//
// The crediting and spending transactions are those of Core's
// BuildCreditingTransaction and BuildSpendingTransaction
// (src/test/util/transaction_utils.cpp), copied here because that file is
// test-only code.

#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <script/script_error.h>
#include <util/strencodings.h>

#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "error_names.h"

namespace {

std::vector<std::string> Split(const std::string& s, char sep)
{
    std::vector<std::string> out;
    std::string cur;
    for (char c : s) {
        if (c == sep) {
            out.push_back(cur);
            cur.clear();
        } else {
            cur.push_back(c);
        }
    }
    out.push_back(cur);
    return out;
}

std::vector<unsigned char> Hex(const std::string& s)
{
    if (!IsHex(s) && !s.empty()) throw std::runtime_error("bad hex: " + s);
    return ParseHex(s);
}

// Core's flag names as in src/test/transaction_tests.cpp (mapFlagNames).
const std::map<std::string, unsigned int> FLAG_NAMES = {
    {"P2SH", SCRIPT_VERIFY_P2SH},
    {"STRICTENC", SCRIPT_VERIFY_STRICTENC},
    {"DERSIG", SCRIPT_VERIFY_DERSIG},
    {"LOW_S", SCRIPT_VERIFY_LOW_S},
    {"NULLDUMMY", SCRIPT_VERIFY_NULLDUMMY},
    {"SIGPUSHONLY", SCRIPT_VERIFY_SIGPUSHONLY},
    {"MINIMALDATA", SCRIPT_VERIFY_MINIMALDATA},
    {"DISCOURAGE_UPGRADABLE_NOPS", SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS},
    {"CLEANSTACK", SCRIPT_VERIFY_CLEANSTACK},
    {"CHECKLOCKTIMEVERIFY", SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY},
    {"CHECKSEQUENCEVERIFY", SCRIPT_VERIFY_CHECKSEQUENCEVERIFY},
    {"WITNESS", SCRIPT_VERIFY_WITNESS},
    {"DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM},
    {"MINIMALIF", SCRIPT_VERIFY_MINIMALIF},
    {"NULLFAIL", SCRIPT_VERIFY_NULLFAIL},
    {"WITNESS_PUBKEYTYPE", SCRIPT_VERIFY_WITNESS_PUBKEYTYPE},
    {"CONST_SCRIPTCODE", SCRIPT_VERIFY_CONST_SCRIPTCODE},
    {"TAPROOT", SCRIPT_VERIFY_TAPROOT},
    {"DISCOURAGE_UPGRADABLE_PUBKEYTYPE", SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_PUBKEYTYPE},
    {"DISCOURAGE_OP_SUCCESS", SCRIPT_VERIFY_DISCOURAGE_OP_SUCCESS},
    {"DISCOURAGE_UPGRADABLE_TAPROOT_VERSION", SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_TAPROOT_VERSION},
};

unsigned int ParseFlags(const std::string& s)
{
    unsigned int flags = 0;
    if (s.empty()) return flags;
    for (const auto& name : Split(s, ',')) {
        if (name.empty() || name == "NONE") continue;
        auto it = FLAG_NAMES.find(name);
        if (it == FLAG_NAMES.end()) throw std::runtime_error("bad flag: " + name);
        flags |= it->second;
    }
    return flags;
}

CScriptWitness ParseWitness(const std::string& s)
{
    auto colon = s.find(':');
    if (colon == std::string::npos) throw std::runtime_error("bad witness: " + s);
    size_t n = std::stoul(s.substr(0, colon));
    CScriptWitness w;
    if (n == 0) return w;
    auto items = Split(s.substr(colon + 1), ',');
    if (items.size() != n) throw std::runtime_error("witness count mismatch: " + s);
    for (const auto& item : items) w.stack.push_back(Hex(item));
    return w;
}

CMutableTransaction BuildCreditingTransaction(const CScript& scriptPubKey, CAmount nValue)
{
    CMutableTransaction txCredit;
    txCredit.version = 1;
    txCredit.nLockTime = 0;
    txCredit.vin.resize(1);
    txCredit.vout.resize(1);
    txCredit.vin[0].prevout.SetNull();
    txCredit.vin[0].scriptSig = CScript() << CScriptNum(0) << CScriptNum(0);
    txCredit.vin[0].nSequence = CTxIn::SEQUENCE_FINAL;
    txCredit.vout[0].scriptPubKey = scriptPubKey;
    txCredit.vout[0].nValue = nValue;
    return txCredit;
}

CMutableTransaction BuildSpendingTransaction(const CScript& scriptSig, const CScriptWitness& scriptWitness, const CTransaction& txCredit)
{
    CMutableTransaction txSpend;
    txSpend.version = 1;
    txSpend.nLockTime = 0;
    txSpend.vin.resize(1);
    txSpend.vout.resize(1);
    txSpend.vin[0].scriptWitness = scriptWitness;
    txSpend.vin[0].prevout.hash = txCredit.GetHash();
    txSpend.vin[0].prevout.n = 0;
    txSpend.vin[0].scriptSig = scriptSig;
    txSpend.vin[0].nSequence = CTxIn::SEQUENCE_FINAL;
    txSpend.vout[0].scriptPubKey = CScript();
    txSpend.vout[0].nValue = txCredit.vout[0].nValue;
    return txSpend;
}

} // namespace

int main()
{
    std::string line;
    int rows = 0;
    while (std::getline(std::cin, line)) {
        if (line.empty() || line[0] == '#') continue;
        auto f = Split(line, '\t');
        if (f.size() != 8) {
            std::cerr << "expected 8 columns: " << line << "\n";
            return 2;
        }
        const unsigned int flags = ParseFlags(f[1]);
        const auto sigBytes = Hex(f[2]);
        const auto spkBytes = Hex(f[3]);
        const auto creditBytes = Hex(f[5]);
        const CScript scriptSig(sigBytes.begin(), sigBytes.end());
        const CScript scriptPubKey(spkBytes.begin(), spkBytes.end());
        const CScript creditScript(creditBytes.begin(), creditBytes.end());
        const CScriptWitness witness = ParseWitness(f[4]);
        const CAmount value = std::stoll(f[6]);
        const bool carries = f[7] == "1";

        const CTransaction credit{BuildCreditingTransaction(creditScript, value)};
        const CMutableTransaction spend = carries
            ? BuildSpendingTransaction(scriptSig, witness, credit)
            : BuildSpendingTransaction(CScript(), CScriptWitness(), credit);
        PrecomputedTransactionData txdata;
        txdata.Init(spend, std::vector<CTxOut>{credit.vout[0]});
        const MutableTransactionSignatureChecker checker(&spend, 0, credit.vout[0].nValue, txdata, MissingDataBehavior::ASSERT_FAIL);

        ScriptError err = SCRIPT_ERR_UNKNOWN_ERROR;
        const bool ok = VerifyScript(scriptSig, scriptPubKey, &witness, flags, checker, &err);
        if (ok != (err == SCRIPT_ERR_OK)) {
            std::cerr << "verdict and error disagree on " << f[0] << "\n";
            return 3;
        }
        std::cout << line << '\t' << ErrorName(err) << '\n';
        ++rows;
    }
    std::cerr << rows << " rows\n";
    return 0;
}
